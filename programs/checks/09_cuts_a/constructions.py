"""The constructions of part 09_cuts_a (relays, stacks, sweeps), carried out on actual words.

A family member is a dict port -> word (tuple of vertices).  Ports are (vertex, +1/-1), and 'F','G' for the two
positive starts at v, 'al','be','ph' for the three additional ports alpha, beta, phi of a relay.
Local flexible families are found by brute force (program fam); everything built from them follows the text.
Every constructed member is validated (arms, edge counts, terminal counts); every constructed family is
tested against all exterior matchings.
"""
import os, random, subprocess, itertools
from collections import Counter
HERE = os.path.dirname(os.path.abspath(__file__))
FAM = os.path.join(HERE, 'fam')
rng = random.Random(7)
BUDGET = 30000000
_mem = {}

def _call(line, budget):
    if (line, budget) not in _mem:
        out = subprocess.run([FAM, str(budget)], input=line + '\n', capture_output=True, text=True).stdout.split('\n')
        _mem[line, budget] = out
    return _mem[line, budget]

def fam(kind, order, adj, mark=0, excl=None, budget=BUDGET):
    """Flexible family of systems for the order, or None.  excl = pair of ports (in the port names)."""
    n = len(order); rk = {u: i for i, u in enumerate(order)}
    E = ['%d%d' % (i, j) for i in range(n) for j in range(i + 1, n) if order[j] in adj[order[i]]]
    names = [(u, s) for u in order for s in (-1, 1)]
    if kind == 'D': names[0], names[1] = 'F', 'G'
    ex = '-' if excl is None else '%d,%d' % (names.index(excl[0]), names.index(excl[1]))
    out = _call('%s %d %d 1 %s %s' % (kind, n, mark, ex, ' '.join(E)), budget)
    if out[0] == 'GAVEUP': raise RuntimeError('undecided')
    if out[0] == 'NO': return None
    return [dict(zip(names, [tuple(order[int(c)] for c in w) for w in l.split()])) for l in out[1:] if l.strip()]

def matching(S):
    e = {}
    for p, w in S.items(): e.setdefault(w[-1], []).append(p)
    assert all(len(x) == 2 for x in e.values()), S
    m = {}
    for a, b in e.values(): m[a] = b; m[b] = a
    return m

def flexible(family):
    """Is the set of terminal matchings of the family flexible?  Exact."""
    ports = list(family[0]); idx = {p: i for i, p in enumerate(ports)}; N = len(ports)
    As = set()
    for S in family:
        m = matching(S); As.add(tuple(idx[m[p]] for p in ports))
    As = list(As); rng.shuffle(As)
    def rec(M):
        try: p = M.index(-1)
        except ValueError:
            for A in As:
                q = 0; c = 0
                while True:
                    q = M[A[q]]; c += 2
                    if q == 0: break
                if c == N: return True
            return False
        for q in range(p + 1, N):
            if M[q] < 0:
                M[p] = q; M[q] = p
                if not rec(M): return False
                M[p] = M[q] = -1
        return True
    return rec([-1] * N)

def thin(it, cap=4000):
    L = list(it)
    return L if len(L) <= cap else rng.sample(L, cap)

def edges_between(adj, X, Y):
    return {frozenset((a, b)) for a in X for b in Y if b in adj[a]}

def validate(S, order, adj, edges, ends2, origin):
    """order: linear order used for the sign conditions; origin: port -> (vertex, sign or None, allowed set)."""
    rk = {u: i for i, u in enumerate(order)}
    use = Counter(); t = Counter()
    for p, w in S.items():
        o, s, allowed = origin(p)
        assert w[0] == o and len(set(w)) == len(w), (p, w)
        for a, b in zip(w, w[1:]):
            assert b in adj[a], (p, w); use[frozenset((a, b))] += 1
        if s is not None: assert all((rk[u] > rk[o]) if s > 0 else (rk[u] < rk[o]) for u in w[1:]), (p, w, order)
        if allowed is not None: assert all(u in allowed for u in w[1:]), (p, w)
        t[w[-1]] += 1
    assert set(use) == set(edges) and all(c == 2 for c in use.values()), (use, edges)
    assert all(t[u] == 2 for u in ends2) and sum(t.values()) == 2 * len(ends2), t

# ---------------------------------------------------------------- relays
class Relay:
    """K: list of vertices in order; members: dicts on all starts of K and al, be, ph; tau: greatest contact of x."""
    def __init__(self, K, tau, members, adj, v, x, check=True):
        self.K, self.tau, self.members = K, tau, members
        E = edges_between(adj, K, K) | edges_between(adj, K, [v, x])
        for L in members:
            assert len(L[tau, 1]) > 1 and L[tau, 1][-1] == x and len(L['ph']) > 1
            R = {p: w for p, w in L.items() if p != (tau, 1)}
            def orig(p):
                if p in ('al', 'be'): return v, None, set(K)
                if p == 'ph': return x, None, set(K)
                return p[0], p[1], None
            # validate terminals on R(K), edges on all paths
            t = Counter(w[-1] for w in R.values())
            assert all(t[u] == 2 for u in K + [v]) and sum(t.values()) == 2 * len(K) + 2
            use = Counter()
            for p, w in L.items():
                o, s, al = orig(p)
                assert w[0] == o and len(set(w)) == len(w)
                rk = {u: i for i, u in enumerate([v] + K + [x])}
                if s: assert all((rk[u] - rk[o]) * s > 0 for u in w[1:]), (p, w)
                if al: assert all(u in al for u in w[1:])
                for a, b in zip(w, w[1:]): assert b in adj[a]; use[frozenset((a, b))] += 1
            assert set(use) == E and all(c == 2 for c in use.values())
        if check:
            assert flexible([{p: w for p, w in L.items() if p != (tau, 1)} for L in members]), 'relay not flexible'

def relay_single(D, typ, family, adj, v, x, check=True):
    t = [u for u in D if x in adj[u]]; i = [u for u in reversed(D) if v in adj[u]]
    out = []
    for S in family:
        for lam, mu in (('al', 'be'), ('be', 'al')):
            L = {(u, s): S[u, s] for u in D for s in (-1, 1)}
            L['ph'] = (x,) + S[t[0], 1]
            for a, b in zip(t, t[1:]): L[a, 1] = (a, x) + S[b, 1]
            L[t[-1], 1] = (t[-1], x)
            if typ == 'a':
                L[lam] = (v,) + S[i[0], -1]; L[mu] = (v,)
                for a, b in zip(i, i[1:]): L[a, -1] = (a, v) + S[b, -1]
                L[i[-1], -1] = (i[-1], v)
            elif typ == 'b':
                L[lam] = S[v, 1]; L[mu] = (v,)
            else:
                L['al'], L['be'] = S['F'], S['G']
            out.append(L)
            if typ == 'c': break
    return Relay(list(D), t[-1], thin(out), adj, v, x, check)

def at(S, v): return [p for p, w in S.items() if w[-1] == v]

def relay_compose(R1, R2, adj, v, x, check=True):
    out = []
    for L1, L2 in thin(itertools.product(R1.members, R2.members), 2000):
        g, d = at(L2, v)
        for c, e in ((g, d), (d, g)):
            L = {p: w for p, w in L1.items() if p not in ('al', 'be')}
            L.update({p: w for p, w in L2.items() if p != 'ph'})
            L[c] = L2[c] + L1['al'][1:]; L[e] = L2[e] + L1['be'][1:]
            L[R1.tau, 1] = L1[R1.tau, 1] + L2['ph'][1:]
            out.append(L)
    return Relay(R1.K + R2.K, R2.tau, out, adj, v, x, check)

# ---------------------------------------------------------------- double systems
class Double:
    """order: v first; members on 'F','G' and the starts of the other vertices."""
    def __init__(self, order, members, adj, mark, check=True):
        self.order, self.members, self.mark = order, members, mark
        v = order[0]; x = order[-1]
        E = edges_between(adj, order, order)
        for S in members:
            validate(S, order, adj, E, order, lambda p: (v, 1, None) if p in ('F', 'G') else (p[0], p[1], None))
            assert len(S['F']) > 1 and len(S['G']) > 1
            if mark == 1: assert x in S['F']
            if mark == 2: assert S['F'][1] == x == S['G'][1]
        if check: assert flexible(members), 'double not flexible'

def stack(R, T, adj, check=True):
    v = T.order[0]; x = T.order[-1]; out = []
    for L, S in thin(itertools.product(R.members, T.members), 2000):
        g, d = at(S, v); k = S['F'].index(x)
        for c, e in ((g, d), (d, g)):
            P = {p: w for p, w in S.items()}
            P.update({p: w for p, w in L.items() if p not in ('al', 'be', 'ph')})
            P[c] = S[c] + L['al'][1:]; P[e] = S[e] + L['be'][1:]
            P['F'] = S['F'][:k + 1] + L['ph'][1:]
            P[R.tau, 1] = L[R.tau, 1] + S['F'][k + 1:]
            out.append(P)
    return Double([v] + R.K + T.order[1:], out, adj, 1, check)

def two_marks(T, a, b, adj, check=True):
    v = T.order[0]; x = T.order[-1]; out = []
    for S in T.members:
        g, d = at(S, v); U = {'F': S['F'][2:], 'G': S['G'][2:]}
        for c, e in ((g, d), (d, g)):
            for l, m in (('F', 'G'), ('G', 'F')):
                for r, q in (('F', 'G'), ('G', 'F')):
                    P = dict(S)
                    P[c] = S[c] + (b, a); P[e] = S[e]
                    P[b, -1] = (b, v, a); P[a, -1] = (a, v)
                    P[l] = (v, x, a, b); P[a, 1] = (a, x, b)
                    P[m] = (v, x) + U[r]; P[b, 1] = (b, x) + U[q]
                    out.append(P)
    return Double([v, a, b] + T.order[1:], thin(out), adj, 2, check)

def singleton_top(R, j, v, x, adj, check=True):
    out = []
    for L in R.members:
        for F, G in (('F', 'G'), ('G', 'F')):
            for opt in 'AB':
                P = {p: w for p, w in L.items() if p not in ('al', 'be', 'ph')}
                P[F] = (v,) + L['ph']; P[j, -1] = (j,) + L['be']; P[x, 1] = (x,)
                if opt == 'A':
                    P[R.tau, 1] = L[R.tau, 1] + (j,); P[j, 1] = (j, x); P[G] = (v, j); P[x, -1] = (x,) + L['al']
                else:
                    P[j, 1] = (j,); P[G] = (v, x, j); P[x, -1] = (x, j) + L['al']
                out.append(P)
    return Double([v] + R.K + [j, x], out, adj, 0, check)

def sweep(J, family, v, x, adj, check=True):
    j = J[-1]; t = [u for u in J[:-1] if x in adj[u]]; u = [w for w in reversed(J[:-1]) if v in adj[w]]
    r = len(u); src = [(w, -1) for w in u] + [(x, -1), (j, -1)]
    rows = [rho for rho in itertools.permutations(range(r + 2))
            if all(rho[i] > i for i in range(r))]        # targets 0..r-1 = u_1..u_r, r and r+1 = stop
    out = []
    for S, rho, opt in thin(itertools.product(family, rows, 'AB'), 6000):
        P = {(w, s): S[w, s] for w in J for s in (-1, 1)}
        P['F'] = (v, x) + S[t[0], 1]; P[x, 1] = (x,)
        for a, b in zip(t, t[1:]): P[a, 1] = (a, x) + S[b, 1]
        if opt == 'A':
            P[t[-1], 1] = (t[-1], x) + S[j, 1]; P[j, 1] = (j, x); P['G'] = (v,) + S[j, -1]; Q = {(x, -1): (x, v)}
        else:
            P[t[-1], 1] = (t[-1], x); P[j, 1] = S[j, 1]; P['G'] = (v, x) + S[j, -1]; Q = {(x, -1): (x, j, v)}
        Q[j, -1] = (j, v)
        for w in u: Q[w, -1] = (w, v)
        for s, k in zip(src, rho): P[s] = Q[s] + (S[u[k], -1] if k < r else ())
        out.append(P)
    return Double([v] + list(J) + [x], out, adj, 1, check)

# ---------------------------------------------------------------- searching orders
def find_order(first, rest, adj, kind='S', mark=0, last=None, tries=400):
    """Random flexible order of first+rest beginning with `first` (free if None), ending with `last` if given."""
    rest = [u for u in rest if u != last]
    seen = 0; und = 0
    perms = list(itertools.permutations(rest)) if len(rest) <= 6 else None
    rng.shuffle(perms)
    for p in perms[:tries]:
        o = ([first] if first is not None else []) + list(p) + ([last] if last is not None else [])
        try: F = fam(kind, o, adj, mark, budget=3000000)
        except RuntimeError: und += 1; continue
        if F: return o, F
    raise LookupError('no order found (%d undecided)' % und)
