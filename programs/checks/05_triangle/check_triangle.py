"""Checks for Section "Triangle-free graphs" (part 05_triangle).

Run:  nice -n 19 python3 check_triangle.py
Implements the construction of the section and tests every intermediate claim.
Starts are pairs (v, sign); the vertices are renamed 0..n-1 by their position in the reserved order.
"""
import os, random, sys, time
from collections import Counter
from itertools import combinations, permutations, product
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
from eppdc_check import system_errors
random.seed(1)
STAT = Counter()


# ---------- graphs: adjacency = list of sets ----------
def comps(adj, S):
    S, out = set(S), []
    while S:
        st = [S.pop()]; c = set(st)
        while st:
            for w in adj[st.pop()] & S:
                S.discard(w); c.add(w); st.append(w)
        out.append(c)
    return out


def connected(adj):
    return len(comps(adj, range(len(adj)))) == 1


def invariant(adj):
    n = len(adj); col = [len(a) for a in adj]
    for _ in range(n):
        sig = [(col[v], tuple(sorted(col[w] for w in adj[v]))) for v in range(n)]
        names = {s: i for i, s in enumerate(sorted(set(sig)))}
        new = [names[s] for s in sig]
        if len(set(new)) == len(set(col)):
            col = new; break
        col = new
    sizes = tuple(sorted(Counter(sig).items()))
    return sizes, col


def isomorphic(a, ca, b, cb):
    n = len(a); order = sorted(range(n), key=lambda v: (Counter(ca)[ca[v]], ca[v])); f = {}
    def go(k):
        if k == n:
            return True
        v = order[k]
        for w in range(n):
            if cb[w] == ca[v] and w not in f.values() and \
               all((u in a[v]) == (f[u] in b[w]) for u in f):
                f[v] = w
                if go(k + 1):
                    return True
                del f[v]
        return False
    return go(0)


def generate(nmax, triangle_free=True):
    """All connected (triangle-free) graphs up to isomorphism; every connected graph on n vertices
    arises from a connected graph on n-1 vertices, because it has a vertex that is not a cut vertex."""
    level = [[set()]]; yield 1, level
    for n in range(2, nmax + 1):
        buckets = {}; new = []
        for g in level:
            for r in range(1, n):
                for N in combinations(range(n - 1), r):
                    if triangle_free and any(b in g[a] for a, b in combinations(N, 2)):
                        continue
                    h = [set(x) for x in g] + [set(N)]
                    for a in N:
                        h[a].add(n - 1)
                    key, c = invariant(h)
                    B = buckets.setdefault(key, [])
                    if not any(isomorphic(h, c, k, ck) for k, ck in B):
                        B.append((h, c)); new.append(h)
        level = new; yield n, level


# ---------- the reserved order ----------
def paths_from(adj, D, v):
    def ext(p):
        yield list(p)
        for w in adj[p[-1]] & D:
            if w not in p:
                yield from ext(p + [w])
    yield from ext([v])


def path_in(adj, K, s, targets):
    prev = {s: None}; q = [s]
    for u in q:
        if u in targets:
            p = []
            while u is not None:
                p.append(u); u = prev[u]
            return p[::-1]
        for w in adj[u] & K:
            if w not in prev:
                prev[w] = u; q.append(w)


def admissible(adj, D, B, P):
    return not any(K & B and K & adj[P[0]] for K in comps(adj, D - set(P)))


def greedy_block(adj, D, B):
    P = [random.choice(sorted(B))]
    while True:
        for K in comps(adj, D - set(P)):
            if K & B and K & adj[P[0]]:
                P = path_in(adj, K, random.choice(sorted(K & B)), adj[P[0]]) + P
                break
        else:
            return P


def block_order(adj, D, Z, mode):
    """One reserved order of the component D of G - Z, as a list of blocks (random choices)."""
    B = {v for v in D if adj[v] & Z}; assert B
    if mode == 'longest':
        allp = [p for v in B for p in paths_from(adj, D, v)]
        m = max(map(len, allp)); P = random.choice([p for p in allp if len(p) == m])
    else:
        P = greedy_block(adj, D, B)
    assert admissible(adj, D, B, P)                       # the property (first-group claim)
    cs = comps(adj, D - set(P)); random.shuffle(cs)
    first = [K for K in cs if K & adj[P[0]]]; second = [K for K in cs if not K & adj[P[0]]]
    out, Z = [P], Z | set(P)
    for i, K in enumerate(first + second):
        if i < len(first):
            assert {w for v in K for w in adj[v] & Z} <= set(P)
        out += block_order(adj, K, Z, mode); Z = Z | K
    return out


def all_orders(adj, D, Z):
    """All reserved orders: every admissible block P and every order of the two groups."""
    B = {v for v in D if adj[v] & Z}
    for P in (p for v in B for p in paths_from(adj, D, v)):
        if not admissible(adj, D, B, P):
            continue
        cs = comps(adj, D - set(P)); Z1 = Z | set(P)
        f = [K for K in cs if K & adj[P[0]]]; s = [K for K in cs if not K & adj[P[0]]]
        for a in permutations(f):
            for b in permutations(s):
                def seq(ks, Z2):
                    if not ks:
                        yield []; return
                    for h in all_orders(adj, ks[0], Z2):
                        for t in seq(ks[1:], Z2 | ks[0]):
                            yield h + t
                for rest in seq(a + b, Z1):
                    yield [P] + rest


# ---------- words, cover ----------
def words(n, H):
    slot = {(v, s): ((v, s), (v,)) for v in range(n) for s in (-1, 1)}
    for i, j in sorted(H, key=lambda e: e[0] - e[1]):
        (a, p), (b, q) = slot[i, 1], slot[j, -1]
        slot[j, -1] = (a, p + (j,)); slot[i, 1] = (b, q + (i,))
    W = {s: w for s, w in slot.values()}; pi = {s: t for t, (s, w) in slot.items()}
    return W, pi


def ncomp(n, edges):
    p = list(range(n))
    def f(x):
        while p[x] != x:
            x = p[x]
        return x
    for a, b in edges:
        p[f(a)] = f(b)
    return len({f(v) for v in range(n)})


def simple(p):
    return len(set(p)) == len(p)


def run(adj0, blocks, trianglefree=True, all_assign=False):
    order = [v for b in blocks for v in b]; n = len(order)
    pos = {v: i for i, v in enumerate(order)}
    adj = [None] * n
    for v in order:
        adj[pos[v]] = {pos[w] for w in adj0[v]}
    G = {(i, j) for i in range(n) for j in adj[i] if i < j}
    C = {(pos[a], pos[b]) for bl in blocks for a, b in zip(bl, bl[1:])}
    assert all(j == i + 1 for i, j in C) and C <= G
    H = G - C; blk = [k for k, b in enumerate(blocks) for _ in b]
    W, pi = words(n, H)
    assert not system_errors(n, H, W)
    # equation (composition) and the reordering "internal first, external by j, then decreasing i"
    ext = sorted(((i, j) for i, j in H if blk[i] != blk[j]), key=lambda e: (e[1], -e[0]))
    itn = sorted(((i, j) for i, j in H if blk[i] == blk[j]), key=lambda e: e[1] - e[0])
    for seq in (sorted(H, key=lambda e: e[1] - e[0]), itn + ext):
        c = {s: s for s in W}
        for i, j in seq:
            c[i, 1], c[j, -1] = c[j, -1], c[i, 1]
        assert c == pi
    P = {v: W[v, -1][::-1] + W[v, 1][1:] for v in range(n)}
    F = [(P[v][0], P[v][-1]) for v in range(n)]
    assert ncomp(n, F + list(C)) == 1; STAT['F u C connected'] += 1
    if not trianglefree:
        return
    read = {}
    for v in range(n):
        read[pi[v, -1]] = P[v]; read[pi[v, 1]] = P[v][::-1]
    assert all(read[t][0] == t[0] for t in read) and len(read) == 2 * n
    for x, y in C:
        for a, b in ((x, y), (y, x)):
            assert b not in read[a, -1] and b not in read[a, 1]; STAT['omit tested'] += 1
    # reinsertion
    nb = [[] for _ in range(n)]
    for a, b in C:
        nb[a].append(b); nb[b].append(a)
    T = [(l + [x, x])[:2] for x, l in enumerate(nb)]
    def build(al):
        tgt = {(x, s): T[x][al[x] ^ (s > 0)] for x in range(n) for s in (-1, 1)}
        return tgt, [(tgt[pi[v, -1]], tgt[pi[v, 1]]) for v in range(n)]
    for al in (product((0, 1), repeat=n) if all_assign else
               [[random.randint(0, 1) for _ in range(n)] for _ in range(3)]):
        assert ncomp(n, build(al)[1] + T) == 1; STAT['F_alpha u J connected'] += 1
    al = [random.randint(0, 1) for _ in range(n)]
    while True:
        tgt, Fa = build(al); k = ncomp(n, Fa)
        if k == 1:
            break
        for x in range(n):
            al[x] ^= 1
            k2 = ncomp(n, build(al)[1])
            al[x] ^= 1
            if ncomp(n, Fa + [tuple(T[x])]) < k:      # switch edge joins two cycles
                assert k2 == k - 1; STAT['switch'] += 1
                al[x] ^= 1; break
        else:
            raise AssertionError('no switch')
    Q = []
    for v in range(n):
        a, b = tgt[pi[v, -1]], tgt[pi[v, 1]]; p = P[v]
        Q.append(((a,) if a != p[0] else ()) + p + ((b,) if b != p[-1] else ()))
    verify(n, G, Q); STAT['EPPDC verified'] += 1


def verify(n, G, Q):
    use = Counter(); deg = Counter()
    assert len(Q) == n
    for p in Q:
        assert simple(p) and len(p) > 1
        for a, b in zip(p, p[1:]):
            use[min(a, b), max(a, b)] += 1
        deg[p[0]] += 1; deg[p[-1]] += 1
    assert set(use) == G and set(use.values()) <= {2}
    assert all(deg[v] == 2 for v in range(n)) and ncomp(n, [(p[0], p[-1]) for p in Q]) == 1


def reserved(adj, mode):
    r = random.randrange(len(adj)); out, Z = [[r]], {r}
    cs = comps(adj, set(range(len(adj))) - Z); random.shuffle(cs)
    for D in cs:
        out += block_order(adj, D, Z, mode); Z = Z | D
    return out


def exhaustive_orders(adj):
    n = len(adj)
    for r in range(n):
        cs = comps(adj, set(range(n)) - {r})
        for c in permutations(cs):
            def seq(ks, Z):
                if not ks:
                    yield []; return
                for h in all_orders(adj, ks[0], Z):
                    for t in seq(ks[1:], Z | ks[0]):
                        yield h + t
            for rest in seq(c, {r}):
                yield [[r]] + rest


def random_graph(n, p, tf):
    adj = [set() for _ in range(n)]; pairs = list(combinations(range(n), 2)); random.shuffle(pairs)
    for v in range(1, n):
        w = random.randrange(v); adj[v].add(w); adj[w].add(v)
    for a, b in pairs:
        if random.random() < p and b not in adj[a] and not (tf and adj[a] & adj[b]):
            adj[a].add(b); adj[b].add(a)
    return adj


def report(title, t0):
    print(f'{title}: OK  {dict(STAT)}  [{time.time() - t0:.1f}s]', flush=True); STAT.clear()


if __name__ == '__main__':
    t = time.time(); counts = {}
    for n, lev in generate(8):
        counts[n] = len(lev)
        if n == 1:
            continue
        for g in lev:
            if n <= 6:
                for b in exhaustive_orders(g):
                    run(g, b, all_assign=(n <= 5)); STAT['orders'] += 1
            else:
                for k in range(20):
                    run(g, reserved(g, ('longest', 'greedy')[k % 2])); STAT['orders'] += 1
    print('connected triangle-free graphs by order:', counts)
    report('A. triangle-free, n<=8 (all reserved orders for n<=6)', t)
    t = time.time()
    for _ in range(1500):
        n = random.randint(9, 40); g = random_graph(n, random.choice((0, .05, .1, .3, 1)), True)
        run(g, reserved(g, 'greedy'))
    for _ in range(300):
        g = random_graph(random.randint(9, 11), random.choice((.05, .15, .3)), True)
        run(g, reserved(g, 'longest'))
    report('B. random triangle-free, 9..40 vertices', t)
    t = time.time(); c2 = {}
    for n, lev in generate(6, False):
        c2[n] = len(lev)
        for g in lev if n > 1 else []:
            for k in (range(40) if n == 6 else exhaustive_orders(g)):
                run(g, reserved(g, ('longest', 'greedy')[k % 2]) if n == 6 else k, trianglefree=False)
    for _ in range(500):
        g = random_graph(random.randint(7, 25), random.choice((.05, .2, .5, .9)), False)
        run(g, reserved(g, 'greedy'), trianglefree=False)
    print('connected graphs by order:', c2)
    report('C. connectivity lemma for connected graphs with triangles allowed', t)
    # D. omission lemma for every ordered graph H on <= 6 vertices, consecutive x,y, no common neighbour
    t = time.time(); sharp = 0
    for n in range(2, 7):
        E = list(combinations(range(n), 2))
        for mask in range(1 << len(E)):
            H = {e for k, e in enumerate(E) if mask >> k & 1}
            good = []
            for x in range(n - 1):
                if (x, x + 1) not in H:
                    N = lambda v: {a + b - v for a, b in H if v in (a, b)}
                    good.append((x, x + 1, bool(N(x) & N(x + 1))))
            if not good:
                continue
            W, pi = words(n, H)
            for v in range(n):
                p = W[v, -1][::-1] + W[v, 1][1:]
                for tt, q in ((pi[v, -1], p), (pi[v, 1], p[::-1])):
                    for x, y, common in good:
                        for a, b in ((x, y), (y, x)):
                            if tt[0] == a:
                                if not common or tt[1] == (1 if b > a else -1):
                                    assert b not in q; STAT['omit tested'] += 1
                                elif b in q:
                                    i = q.index(b); assert i == 2; sharp += 1
    print('violations when x,y have a common neighbour (always as x z y):', sharp)
    report('D. omission lemma, all ordered graphs with n<=6', t)
    # E. the example of the figure: order z,x,y = 0,1,2, reserved edge xy
    W, pi = words(3, {(0, 1), (0, 2)})
    nm = lambda p: ''.join('zxy'[v] for v in p)
    P = [nm(W[v, -1][::-1] + W[v, 1][1:]) for v in range(3)]
    print('E. example: P_z,P_x,P_y =', P, ' pi =', {nm([a]) + '-+'[s > 0]: nm([b]) + '-+'[r > 0] for (a, s), (b, r) in pi.items()})
    verify(3, {(0, 1), (0, 2), (1, 2)}, [(0, 2, 1), (0, 1, 2), (1, 0, 2)]); print('   zyx, zxy, xzy is an Eulerian cover of the triangle: OK')
