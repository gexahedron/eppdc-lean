"""Checks for Section s:circle.  Run: python3 check_circle.py   (vertices = positions 0..n-1)

A. th:circle for all labelled graphs with n<=6 (natural circular order) and random graphs
   n<=12 with random circular orders: pairing rule, nested arcs, chains = paths, edges
   covered twice, ends, transitions, trivial members.  "If" part of cor:compatible.
B. The O(n+m) procedure of the closing paragraph gives the same paths.
C. "Only if" part of cor:compatible by enumerating ALL covers, graphs with n<=4.
"""
import itertools, random
from collections import Counter

def E(a, b): return (a, b) if a < b else (b, a)

def clockwise(n, edges, pos):
    N = {v: [] for v in range(n)}
    for a, b in edges: N[a].append(b); N[b].append(a)
    for v in N: N[v].sort(key=lambda u: (pos[u] - pos[v]) % n)
    return N

def build(n, edges, pos):
    """list of traces [(vertices, copies)], with the arc claim asserted on each"""
    N = clockwise(n, edges, pos)
    partner = {}
    for v, l in N.items():
        for a, b in zip(l, l[1:]):
            r, s = ('R', E(v, a)), ('L', E(v, b))
            assert (r, v) not in partner and (s, v) not in partner
            partner[r, v] = s; partner[s, v] = r
    def extend(c, y):               # copies and vertices after traversing c into y
        cs, vs = [], []
        while (c, y) in partner:
            c = partner[c, y]; y = sum(c[1]) - y
            cs.append(c); vs.append(y)
            assert len(cs) <= 2 * len(edges), "closed chain"
        return cs, vs
    seen, traces = set(), []
    for e in edges:
        for t in 'LR':
            c = (t, e)
            if c in seen: continue
            x, y = e
            c1, v1 = extend(c, y); c0, v0 = extend(c, x)
            cs = c0[::-1] + [c] + c1; vs = v0[::-1] + [x, y] + v1
            assert not seen & set(cs) and len(set(cs)) == len(cs)
            seen |= set(cs)
            traces.append((vs, cs))
    return N, traces

def arc(n, pos, a, b):
    return {(pos[a] + i) % n for i in range((pos[b] - pos[a]) % n + 1)}

def verify(n, edges, pos):
    N, traces = build(n, edges, pos)
    for vs, cs in traces:
        for v2, c2 in ((vs, cs), (vs[::-1], cs[::-1])):      # both directions
            prev = None
            for j, (t, e) in enumerate(c2):
                x, y = v2[j], v2[j + 1]
                assert e == E(x, y)
                A = arc(n, pos, x, y) if t == 'L' else arc(n, pos, y, x)
                if prev is not None:
                    assert prev[1] <= A and pos[y] not in prev[1] and prev[0] != t
                assert {pos[v] for v in v2[:j + 2]} <= A
                prev = (t, A)
        assert len(set(vs)) == len(vs)
    P = [vs for vs, _ in traces] + [[v] for v in range(n) if not N[v]]
    assert len(P) == n
    use = Counter(); ends = {v: [] for v in range(n)}; tr = {v: Counter() for v in range(n)}
    for p in P:
        es = [E(a, b) for a, b in zip(p, p[1:])]
        assert len(set(es)) == len(es)
        use.update(es)
        if es: ends[p[0]].append(es[0]); ends[p[-1]].append(es[-1])
        for a, b, c in zip(p, p[1:], p[2:]): tr[b][frozenset((E(a, b), E(b, c)))] += 1
    assert use == Counter({e: 2 for e in edges})
    for v, l in N.items():
        if l:
            assert sorted(ends[v]) == sorted([E(v, l[0]), E(v, l[-1])])
        else: assert ends[v] == []
        assert tr[v] == Counter({frozenset((E(v, a), E(v, b))): 1 for a, b in zip(l, l[1:])})
    if min((len(l) for l in N.values()), default=0) >= 2:    # cor:compatible, "if"
        assert all(len(set(ends[v])) == 2 for v in range(n)); return P, 1
    return P, 0

def linear(n, edges):
    """closing paragraph; vertices are their positions"""
    T = [(a, b, i) for i, (a, b) in enumerate(edges)] + [(b, a, i) for i, (a, b) in enumerate(edges)]
    for key in (1, 0):
        B = [[] for _ in range(n)]
        for t in T: B[t[key]].append(t)
        T = [t for b in B for t in b]
    lists = [[] for _ in range(n)]
    for v, u, i in T: lists[v].append((u, i))
    m = len(edges); part = [[None, None] for _ in range(2 * m)]   # copy 2i = L, 2i+1 = R
    side = lambda i, v: 0 if edges[i][0] == v else 1
    starts, P = [], []
    for v, l in enumerate(lists):
        l = [t for t in l if t[0] > v] + [t for t in l if t[0] < v]
        if not l: P.append([v]); continue
        for (_, i), (_, j) in zip(l, l[1:]):
            part[2*i+1][side(i, v)] = 2*j; part[2*j][side(j, v)] = 2*i+1
        starts += [(2 * l[0][1], v), (2 * l[-1][1] + 1, v)]
    done = set()
    for c, v in starts:
        if (c, v) in done: continue
        p = [v]
        while c is not None:
            a, b = edges[c // 2]; v = a + b - v; p.append(v)
            last = c; c = part[c][side(c // 2, v)]
        done.add((last, v)); P.append(p)
    return P

canon = lambda P: sorted(min(tuple(p), tuple(p[::-1])) for p in P)

cnt = comp = 0
for n in range(1, 7):
    pairs = list(itertools.combinations(range(n), 2))
    for mask in range(1 << len(pairs)):
        edges = [e for i, e in enumerate(pairs) if mask >> i & 1]
        P, c = verify(n, edges, list(range(n)))
        assert canon(P) == canon(linear(n, edges))
        cnt += 1; comp += c
print(f"A/B exhaustive n<=6: {cnt} graphs PASS, {comp} with minimum degree >=2 (compatible)")

random.seed(1); cnt = comp = 0
for _ in range(20000):
    n = random.randint(2, 12); p = random.random()
    pos = list(range(n)); random.shuffle(pos)
    edges = [e for e in itertools.combinations(range(n), 2) if random.random() < p]
    P, c = verify(n, edges, pos)
    Q = linear(n, [E(pos[a], pos[b]) for a, b in edges])
    assert canon([[pos[v] for v in q] for q in P]) == canon(Q)
    cnt += 1; comp += c
print(f"A/B random n<=12, random circular orders: {cnt} PASS, {comp} compatible")

cnt = covers = 0
for n in range(2, 5):
    pairs = list(itertools.combinations(range(n), 2))
    for mask in range(1 << len(pairs)):
        edges = {e for i, e in enumerate(pairs) if mask >> i & 1}
        deg = [sum(v in e for e in edges) for v in range(n)]
        if 0 in deg or 1 not in deg: continue
        paths = [q for k in range(1, n + 1) for q in itertools.permutations(range(n), k)
                 if q <= q[::-1] and all(E(a, b) in edges for a, b in zip(q, q[1:]))]
        cnt += 1
        for P in itertools.combinations_with_replacement(paths, n):
            if Counter(x for q in P for x in (q[0], q[-1])) != Counter({v: 2 for v in range(n)}): continue
            if Counter(E(a, b) for q in P for a, b in zip(q, q[1:])) != Counter({e: 2 for e in edges}): continue
            covers += 1
            ok = True
            for v in range(n):
                ee = [E(q[0], q[1]) for q in P if len(q) > 1 and q[0] == v] + \
                     [E(q[-1], q[-2]) for q in P if len(q) > 1 and q[-1] == v]
                ok &= len(set(ee)) == 2
            assert not ok
print(f"C all covers of graphs n<=4 with a leaf, no isolated vertex: {cnt} graphs, {covers} covers, none compatible PASS")
