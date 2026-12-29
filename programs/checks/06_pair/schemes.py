"""Constructions of Section 06_pair, transcribed from build/parts/06_pair.tex.

An instance of the pair construction is an ordered graph D on 0..n-1 (natural order), the vertices a=n, b=n+1
and the contacts, given as a dict contact -> 'a' | 'b' | 'c' (c = common).
A scheme is a dict start -> word; starts are (v,-1), (v,+1).
"""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))

TABLE = """13 06 25 47 0231 10 13 210 2 3 321 302
13 06 27 45 021 10 132 210 23 3 31 302
13 07 24 56 0231 10 132 210 2 3 3 3021
13 07 25 46 0231 10 13 210 2 3 32 3021
17 24 03 56 0321 10 132 201 2 3 3 3120
17 24 05 36 03 10 132 201 2 3 321 3120
17 25 03 46 0321 10 13 201 2 3 32 3120
17 25 04 36 032 10 13 201 2 3 321 3120"""


class Sweep:
    """State of the sweep: at[j] = list of (start, word) waiting at the new vertex j."""
    def __init__(self, a, b):
        self.a, self.b = a, b
        self.at = {a: ((a, -1), (a,)), b: ((b, -1), (b,))}
        self.done = {}                                   # start -> word that feeds a contact

    def other(self, j):
        return self.b if j == self.a else self.a

    def copy(self):
        t = Sweep(self.a, self.b); t.at = dict(self.at); t.done = dict(self.done); return t

    def clean(self, j):
        w = self.at[j][1]
        return not (self.a in w and self.b in w)

    def feed(self, j, i):
        s, w = self.at[j]
        self.done[s] = w + (i,)

    def exclusive(self, i, j):
        self.feed(j, i); self.at[j] = ((i, 1), (i, j))

    def common(self, i, j):
        k = self.other(j)
        assert self.clean(k), "crossing word is not clean"
        assert self.at[k][0] != (self.a, -1), "a^- would reach b"
        self.feed(j, i)
        s, w = self.at[k]
        self.at[j] = (s, w + (i, j)); self.at[k] = ((i, 1), (i, k))


def run_sweep(sw, contacts, order, a_seen, last_owner):
    """Ordinary sweep over ``order``; ``last_owner`` owns the exclusive contact that follows the list."""
    a, b = sw.a, sw.b
    for t, i in enumerate(order):
        ty = contacts[i]
        if ty == 'c':
            nxt = next((contacts[c] for c in order[t:] if contacts[c] != 'c'), last_owner)
            j = a if not a_seen else (a if nxt == 'a' else b)
            sw.common(i, j)
        else:
            sw.exclusive(i, a if ty == 'a' else b)
            a_seen = a_seen or ty == 'a'
    return a_seen


def hyp_i(contacts):
    o = sorted(contacts)
    return bool(o) and 'a' in contacts.values() and contacts[o[-1]] != 'c'


def hyp_ii(contacts):
    o = sorted(contacts); v = [contacts[c] for c in o]
    return len(v) >= 3 and 'a' in v and v[-1] == 'c' and v[-2] == 'b'


def pair_schemes(n, contacts):
    """Return the named schemes of the proof as list of (name, scheme); the lists 'open', 'closed', 'obstr'."""
    a, b = n, n + 1
    o = sorted(contacts); ap, bp = (a, 1), (b, 1)
    out = {'open': [], 'closed': [], 'obstr': []}

    def add(kind, sw, extra):
        W = dict(sw.done)
        for s, w in extra:
            assert s not in W, (s, W); W[s] = w
        out[kind].append(W)
    if hyp_i(contacts):
        i = o[-1]; j = a if contacts[i] == 'a' else b; k = a + b - j
        base = Sweep(a, b); run_sweep(base, contacts, o[:-1], False, contacts[i])
        F, C = base.at[j], base.at[k]; ip = (i, 1)
        assert base.clean(k)
        s = base.copy(); s.exclusive(i, j)
        P, Q = s.at[a], s.at[b]
        assert s.clean(a) and s.clean(b)
        add('open', s, [(Q[0], Q[1] + (a,)), (P[0], P[1] + (b,)), (ap, (a,)), (bp, (b,))])
        add('open', s, [(Q[0], Q[1] + (a,)), P, (ap, (a, b)), (bp, (b,))])
        c = base.copy(); c.done[C[0]] = C[1] + (j, i)
        if j == a:
            add('closed', c, [F, (ip, (i, a, b)), (ap, (a,)), (bp, (b,))])
            add('closed', c, [F, (ip, (i, a)), (ap, (a, b)), (bp, (b,))])
        else:
            add('closed', c, [F, (ip, (i, b, a)), (ap, (a,)), (bp, (b,))])
            if base.clean(b):
                add('closed', c, [(F[0], F[1] + (a,)), (ip, (i, b)), (ap, (a,)), (bp, (b,))])
            else:
                r = len(o) - 1
                while contacts[o[r - 1]] == 'c': r -= 1
                run = o[r:-1]; assert run
                t = Sweep(a, b); run_sweep(t, contacts, o[:r], False, 'x')
                assert t.clean(a) and t.clean(b)
                for c0 in run: t.common(c0, a)
                C2, F2 = t.at[b], t.at[a]; assert C2[0] == C[0] == (run[-1], 1)
                t.done[C2[0]] = C2[1] + (i,)
                add('obstr', t, [F2, (ip, (i, b, a)), (ap, (a, b)), (bp, (b,))])
    if hyp_ii(contacts):
        h, i = o[-2], o[-1]; ip = (i, 1)
        s = Sweep(a, b); run_sweep(s, contacts, o[:-1], False, 'x')
        P, Q = s.at[a], s.at[b]; assert s.clean(a) and s.clean(b) and Q == ((h, 1), (h, b)) and P[0][1] == 1
        t = s.copy(); t.done[P[0]] = P[1] + (i,)
        add('open', t, [(Q[0], (h, b, i, a)), (ip, (i, b, a)), (ap, (a, b)), (bp, (b,))])
        t = s.copy(); t.done[P[0]] = P[1] + (b, i)
        add('open', t, [(Q[0], (h, b, i, a)), (ip, (i, a, b)), (ap, (a,)), (bp, (b,))])
        t = s.copy(); t.done[Q[0]] = (h, b, a, i)
        add('closed', t, [(P[0], P[1] + (i, b)), (ip, (i, b, a)), (ap, (a,)), (bp, (b,))])
        r = len(o) - 2
        while contacts[o[r - 1]] == 'c': r -= 1
        run = o[r:-2]
        t = Sweep(a, b); run_sweep(t, contacts, o[:r], False, 'x')
        j = b if len(run) % 2 == 0 else a; k = a + b - j
        full = (t.at[k][0], t.at[k][1] + (j,)); cl = t.at[j]
        for c0 in run:
            k = a + b - j
            t.done[full[0]] = full[1] + (c0,)
            full, cl = (cl[0], cl[1] + (c0, k)), ((c0, 1), (c0, k)); j = k
        assert j == b
        t.done[full[0]] = full[1] + (h,); t.done[(h, 1)] = (h, b, i)
        add('obstr', t, [(cl[0], cl[1] + (i, a)), (ip, (i, a)), (ap, (a, b)), (bp, (b,))])
    return out


def kfour_schemes(n, contacts):
    """contacts: contact -> 'a' (only y), 'b' (only x), 'c' (both); new vertices y,a,b,x = n..n+3."""
    y, x = n, n + 3; o = sorted(contacts); z = o[-1]
    assert contacts[z] == 'b' and 'a' in contacts.values()
    s = Sweep(y, x); run_sweep(s, contacts, o[:-1], False, 'b')
    P, Q = s.at[y], s.at[x]; assert s.clean(y) and P[0][1] == 1
    six = [(y, 1), (y + 1, -1), (y + 1, 1), (y + 2, -1), (y + 2, 1), (x, 1)]
    A, B = [], []
    for line in TABLE.splitlines():
        w = [tuple(n + int(ch) for ch in t) for t in line.split()[4:]]
        t = s.copy(); t.done[Q[0]] = Q[1] + (z,)
        W = dict(t.done); W.update(zip(six, w[:6])); W[P[0]] = P[1][:-1] + (y,) + w[6]; W[(z, 1)] = (z,) + w[7]
        A.append(W)
        t = s.copy(); t.done[P[0]] = P[1] + (x, z)
        W = dict(t.done); W.update(zip(six, w[:6])); W[Q[0]] = Q[1][:-1] + w[6]; W[(z, 1)] = (z,) + w[7]
        B.append(W)
    return A, B


def scheme_errors(n, R, newedges, contacts, W):
    """Conditions (i)-(iv) of Definition pair:scheme."""
    from eppdc_check import is_arm
    errs = []; E = {frozenset(e) for e in newedges}
    T = {(c, 1) for c in contacts} | {(v, s) for v in R for s in (-1, 1)}
    if set(W) != T: errs.append('starts')
    use = {}
    for s, w in W.items():
        if not is_arm(E, s, w): errs.append(('arm', s, w))
        for e in zip(w, w[1:]): use[frozenset(e)] = use.get(frozenset(e), 0) + 1
    if any(use.get(e, 0) != 2 for e in E): errs.append('edges')
    for c in contacts:
        ws = [w for w in W.values() if w[-1] == c]
        if len(ws) != 1: errs.append(('feed', c))
        elif any(v < n and v >= c for v in ws[0][:-1]): errs.append(('order', c, ws[0]))
    for v in R:
        if sum(w[-1] == v for w in W.values()) != 2: errs.append(('terminal', v))
    return errs


def rest(n, W):
    """The set S and the matching B of a scheme (as dict)."""
    by = {}
    for s, w in W.items():
        if w[-1] >= n: by.setdefault(w[-1], []).append(s)
    B = {}
    for p, q in by.values(): B[p] = q; B[q] = p
    return B


def combine(n, W, sysD):
    out = {s: w for s, w in sysD.items() if s not in W}
    for s, w in W.items():
        out[s] = w + sysD[(w[-1], 1)][1:] if w[-1] < n else w
    return out
