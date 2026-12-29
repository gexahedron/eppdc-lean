"""Usage: check_lemmas.py [ops|delete]   (default: both)
The operations as general lemmas, by brute force on small ordered graphs.
double:leaf  : all D with 3..5 vertices, l=0 leaf at v=1; S = all systems satisfying the hypotheses, and random
               flexible subfamilies of them.
double:two   : all D with 3..5 vertices, y=0, x=n-1 not adjacent; the same kinds of S.
double:cut   : all v+D with |D| <= 4 and all (a, b, z); S = all unit systems satisfying (i)-(iii), and random
               strong subfamilies.
double:delete: blocks obtained from all systems (one block, or negative and positive arms) on graphs
               with 4 or 5 vertices, thinned out at random as long as (iii) holds (E' = the edges missing from K_n; the
               statement concerns only the new blocks on D-E').
double:link  : all m <= 60.
For 5 vertices a random third of the graphs is used in double:two and a quarter in double:cut, with at most CAP systems per graph (the hypotheses of the
lemmas are verified for the resulting set, so every tested instance is a legitimate one)."""
from itertools import combinations, islice
from model import *
from eppdc_check import all_systems, all_matchings, all_arms
random.seed(3)
CACHE = {}
CAP = 1500
OPS, DEL = 'delete' not in sys.argv, 'ops' not in sys.argv


def mats(ports):
    k = tuple(sorted(ports, key=str))
    if k not in CACHE: CACHE[k] = list(all_matchings(k))
    return CACHE[k]


def flexible(As):
    u = list({frozenset(frozenset(x) for x in A.items()): A for A in As}.values())
    if not u: return False
    return all(any(closes(A, M) for A in u) for M in mats(u[0]))


def graphs(n):
    P = list(combinations(range(n), 2))
    for b in range(1 << len(P)): yield [P[i] for i in range(len(P)) if b >> i & 1]


def subfamilies(S, tries=4):
    """S if flexible, and random flexible subfamilies obtained by discarding members"""
    if len(S) > CAP: S = random.sample(S, CAP)
    if not flexible(map(match, S)): return
    yield S
    for _ in range(tries):
        T = S[:]; random.shuffle(T); T = T[:max(1, len(T) // 2)]
        while len(T) > 1 and flexible(map(match, T)): best = T; T = T[:len(T) * 3 // 4]; ok = best
        if 'ok' in locals(): yield ok; del ok


fail = 0
cnt = Counter()
for n in (3, 4, 5) if OPS else ():
    for e in graphs(n - 1):
        E = [(0, 1)] + [(a + 1, b + 1) for a, b in e]
        S = [s for s in islice(all_systems(n, E), 20 * CAP) if len(s[1, 1]) > 1 and len(s[0, 1]) > 2]
        for T in subfamilies(S):
            U = [u for u in (op_leaf(s, 0, 1) for s in T) if u]
            cnt["leaf", n] += 1
            if any(unit_errors(1, range(2, n), E[1:], u) for u in U) or not flexible(map(match, U)): fail += 1; print("LEAF", E)
print(dict(cnt), "fail", fail, flush=True)
for n in (3, 4, 5) if OPS else ():
    for E in graphs(n):
        if (0, n - 1) in E or (n == 5 and random.random() > .34): continue
        S = [s for s in islice(all_systems(n, E), 20 * CAP) if n - 1 in s[0, 1] and s[n - 1, -1][-1] != 0]
        for T in subfamilies(S, 1):
            U = [u for s in T for u in op_two(s, 0, n - 1, -1)]
            cnt["two", n] += 1
            if any(unit_errors(-1, range(n), E + [(0, n - 1), (-1, 0), (-1, n - 1)], u) for u in U) \
               or any(u[n - 1, -1] != (n - 1, 0, -1) for u in U) or not flexible(map(match, U)): fail += 1; print("TWO", E)
print(dict(cnt), "fail", fail, flush=True)


def unit_systems(n, E, limit=6000):
    """all two-fold unit systems on 0, {1..n-1}"""
    ports = [F1, F2] + [(w, s) for w in range(1, n) for s in (-1, 1)]
    arms = [[w for w in all_arms(n, E, (0, 1)) if len(w) > 1]] * 2 + [all_arms(n, E, p) for p in ports[2:]]
    use, end, cur, out = Counter(), Counter(), {}, []
    def rec(i):
        if len(out) >= limit: return
        if i == len(ports):
            if all(use[tuple(sorted(e))] == 2 for e in E): out.append(dict(cur))
            return
        for w in arms[i]:
            es = [tuple(sorted(x)) for x in zip(w, w[1:])]
            if end[w[-1]] == 2 or any(use[x] == 2 for x in es): continue
            for x in es: use[x] += 1
            end[w[-1]] += 1; cur[ports[i]] = w; rec(i + 1)
            end[w[-1]] -= 1
            for x in es: use[x] -= 1
    rec(0); return out


for n in (3, 4, 5) if OPS else ():
    for E in graphs(n):
        if n == 5 and random.random() > .25: continue
        N = [b for a, b in E if a == 0]
        if len(N) < 2 or len(N) == n - 1: continue
        S = unit_systems(n, E)
        for z in range(1, n):
            if z in N: continue
            for i in range(1, n):
                for j in range(1, n):
                    if i == j: continue
                    a, b = (i, -1), (j, -1); T = []
                    for u in S:
                        if u[a][-1] != 0 or 0 in u[b] or z not in u[b]: continue
                        q = u[b][u[b].index(z):]
                        if set(q) & set(u[a]) or max(q) >= i: continue
                        T.append(u)
                    if not T: continue
                    cnt["cut hypotheses (i)-(iii)", n] += 1
                    for R in subfamilies(T, 1):
                        U = [op_cut(u, a, b, z, 0) for u in R]; cnt["cut", n] += 1
                        if any(unit_errors(0, range(1, n), E + [(0, z)], u) for u in U) or any(u[b][-1] != 0 for u in U) \
                           or not flexible(map(match, U)): fail += 1; print("CUT", E, a, b, z)
print(dict(cnt), "fail", fail, flush=True)
def comp_at(vec, a, verts):
    """partition of verts by the exchanges leading from the last-letter vector a to other members of vec"""
    par = {x: x for x in verts}
    def f(x):
        while par[x] != x: x = par[x]
        return x
    for c in vec:
        d = [i for i in range(len(a)) if a[i] != c[i]]
        if len(d) == 2 and a[d[0]] == c[d[1]] and a[d[1]] == c[d[0]]: par[f(a[d[0]])] = f(a[d[1]])
    return [frozenset(x for x in verts if f(x) == r) for r in {f(x) for x in verts}]


def classes(n, E, k):
    """for k = 1 the set of (up to 30000) systems; for k = 2 the pairs (negative parts, positive parts) with a
    common inventory and common numbers of last letters, largest first"""
    Sy = list(islice(all_systems(n, E), 30000)); random.shuffle(Sy)
    if k == 1: return [[Sy]] if Sy else []
    cl = {}
    for s in Sy:
        N, Q = ({p: w for p, w in s.items() if p[1] == e} for e in (-1, 1))
        key = (frozenset(inv(N.values()).items()), frozenset(Counter(w[-1] for w in N.values()).items()))
        a, b = cl.setdefault(key, ({}, {})); a[tuple(sorted(N.items()))] = N; b[tuple(sorted(Q.items()))] = Q
    return sorted(([list(a.values()), list(b.values())] for a, b in cl.values()), key=lambda x: -min(map(len, x)))[:15]


def del_cases():
    for n in (4, 5):
        for E in graphs(n):
            if len(E) < 2 * n - 3 or (n == 5 and random.random() > .7): continue
            for k in (1, 2):
                for bl in classes(n, E, k):
                    for _ in range(4): yield n, E, k, bl


for n, E, k, bl in del_cases() if DEL else ():
    blocks, sets = [], []
    for opts in bl:
        t = sorted(opts[0]); L = Counter(w[-1] for w in opts[0].values())
        vec = {}
        for o in opts: vec.setdefault(tuple(o[p][-1] for p in t), o)     # one option for every last-letter vector
        V = random.sample(sorted(vec), min(len(vec), 400))
        target = max(comp_at(V, V[0], list(L)), key=len)
        while True:                                                     # keep the options at which target is connected
            W_ = [a for a in V if any(target <= c for c in comp_at(V, a, list(L)))]
            if len(W_) == len(V): break
            V = W_
            if not V: break
        if not V: V = random.sample(sorted(vec), 1); target = frozenset()
        while len(V) > 2:                                               # thin out while target stays connected
            a = random.choice(V); W_ = [b for b in V if b != a]
            if all(any(target <= c for c in comp_at(W_, b, list(L))) for b in W_): V = W_
            else: break
        blocks.append([vec[a] for a in V]); sets.append(target)
    comp = {0}
    while True:
        new = comp.union(*[s for s in sets if s & comp])
        if new == comp: break
        comp = new
    cnt["delete tried", n] += 1
    if len(comp) < n: continue
    cnt["delete", n, "blocks", k] += 1
    if not flexible(match({k_: w for o in c for k_, w in o.items()}) for c in product(*blocks)): fail += 1; print("DELETE", E)
for l in (5, 6):
    for m in range(l + 5, 61):
        sets = [set(range(l - 1)) | {l}] + [{k - 1, k + 1} for k in range(l, m - 4)] + [set(range(m - 5, m + 1))]
        comp = {0}
        for _ in range(m): comp = comp.union(*[s for s in sets if s & comp])
        cnt["link"] += 1; fail += comp != set(range(m + 1))
print(dict(cnt), "fail", fail)
