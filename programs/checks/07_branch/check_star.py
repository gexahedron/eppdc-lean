"""lem:star and lem:glue: explicit constructions over all small units, and independent full-order tests."""
import random, time
from itertools import combinations, permutations, product
from units import *
rnd = random.Random(2)
fails = 0
def flex_bin(n, E):
    return 'flexible 1' in subprocess.run([os.path.join(HERE, '..', 'flex'), 'one', str(n)] + ["%d%d" % tuple(sorted(e)) for e in E], text=True, capture_output=True).stdout

LIB = {}
for d in (1, 2, 3):
    LIB[d] = []
    for E in ordered_D(d):
        for k, kind, S in units_on(d, E):
            seen = {}
            for U in S:                       # one representative for every matching
                for perm in permutations(arrivals(U)):
                    A = pairs_to_matching([q for x, q in by_end(U).items() if x] + [(a, ('E', i)) for i, a in enumerate(perm)])
                    seen.setdefault(frozenset(frozenset(t) for t in A.items()), (U, perm))
            LIB[d].append((d, E, k, kind, list(seen.values())))
bareE = [(1, 2), (0, 1), (0, 2)]
print("units found:", {d: len(LIB[d]) for d in LIB})
K4 = list(combinations(range(4), 2))

def lists(src, tgt):
    s = len(src); out = []
    def rec(i, used, cur):
        if i == s: out.append(dict(cur)); return
        for t in range(min(i + 2, s)):
            if t not in used: rec(i + 1, used | {t}, cur + [(src[i], tgt[t])])
    rec(0, frozenset(), []); return out
def allb(src, tgt): return [dict(zip(src, p)) for p in permutations(tgt)]
def combine(*fs): return [{k: v for f in t for k, v in f.items()} for t in product(*fs)]
L = lambda i: ('L', i)
R = lambda i: ('R', i)

def assignments(part, l, r):
    if part == 'i':
        return combine(allb([L(i) for i in range(1, l + 1)] + ['v+'], [R(i) for i in range(1, r + 1)] + ['*']),
                       allb([R(i) for i in range(1, r + 1)] + ['v-'], [L(i) for i in range(1, l + 1)] + ['*']))
    if part == 'ii':
        if l >= 3 and r >= 3:
            return combine(lists(['v+'] + [L(i) for i in range(l, 0, -1)], ['*', R(r), R(r - 1), R(r - 2)] + [L(i) for i in range(l, 3, -1)]),
                           lists(['v-'] + [R(i) for i in range(1, r + 1)], ['*', L(1), L(2), L(3)] + [R(i) for i in range(1, r - 2)]))
        if (l, r) == (2, 3): return combine(lists(['v+', L(2), L(1)], ['*', R(3), R(2)]), lists(['v-', R(1), R(2), R(3)], ['*', L(1), L(2), R(1)]))
        if (l, r) == (1, 2): return combine(lists(['v-', R(1)], ['*', L(1)]), lists([R(2), L(1), 'v+'], ['*', R(1), R(2)]))
    if part == 'iii': return combine(allb([L(1), 'v+'], [R(1), R(2)]), allb([R(1), R(2), 'v-'], [L(1), '*', '*']))
    if part == 'iv': return combine([{R(4): R(1)}], allb([L(1), L(2), 'v+'], [R(2), R(3), R(4)]), allb([R(1), R(2), R(3), 'v-'], [L(1), L(2), '*', '*']))
    if part == 'v': return combine([{L(1): L(2)}], allb([L(2), L(3), 'v+'], [R(1), R(2), '*']), allb([R(1), R(2), 'v-'], [L(1), L(3), '*']))

def star(part, left, right, cap=None):
    """left, right: units, nearest to v first for the right, farthest first for the left."""
    place, pos = {}, 0
    l = sum(u[2] for u in left); r = sum(u[2] for u in right)
    placed = []; c = 0; n = 1
    for u in right:
        placed.append((u, 1, n - 1, [R(c + i + 1) for i in range(u[2])])); c += u[2]; n += u[0]
    c = l; m = 1
    for u in reversed(left):
        placed.append((u, -1, m - 1, [L(c - u[2] + i + 1) for i in range(u[2])])); c -= u[2]; m += u[0]
    vmap = lambda sg, off: (lambda x: 0 if x == 0 else sg * (x + off))
    edges = {frozenset(map(vmap(sg, off), e)) for (u, sg, off, _) in placed for e in u[1]}
    V = range(-m + 1, n)
    A_all = {}
    sig = assignments(part, l, r)
    choice = [u[4] for (u, _, _, _) in placed]
    combos = product(*choice, sig)
    if cap:
        combos = (tuple(rnd.choice(c) for c in choice) + (rnd.choice(sig),) for _ in range(cap))
    for t in combos:
        dep, arr, arms = {}, {}, {}
        for (u, sg, off, names), (U, perm) in zip(placed, t):
            f = vmap(sg, off)
            for p, w in U.items():
                w2 = tuple(map(f, w))
                if p[0] == 'F': dep[names[p[1]]] = w2
                elif p in perm: arr[names[perm.index(p)]] = ((f(p[0]), p[1] * sg), w2)
                else: arms[f(p[0]), p[1] * sg] = w2
        arr['v+'] = ((0, 1), (0,)); arr['v-'] = ((0, -1), (0,))
        for q, tg in t[-1].items():
            st, w = arr[q]; arms[st] = w if tg == '*' else w[:-1] + dep[tg]
        A = check(V, edges, arms)
        A_all[frozenset(frozenset(x) for x in A.items())] = A
    return V, edges, list(A_all.values())

def check(V, edges, arms):
    use = {}; assert len(arms) == 2 * len(V)
    for (x, s), w in arms.items():
        assert w[0] == x and len(set(w)) == len(w) and all((y - x) * s > 0 for y in w[1:]), (x, s, w)
        for e in zip(w, w[1:]): use[frozenset(e)] = use.get(frozenset(e), 0) + 1
    assert set(use) == set(edges) and all(c == 2 for c in use.values()), use
    t = by_end(arms); assert all(len(t[x]) == 2 for x in V)
    return pairs_to_matching(t.values())

def sides(l, maxv):
    """All sequences of units with l places and at most maxv vertices."""
    if l == 0: yield []; return
    for d in range(1, maxv + 1):
        if d in LIB:
            for u in LIB[d]:
                if u[2] <= l:
                    for rest in sides(l - u[2], maxv - d): yield [u] + rest

PAT = {'i': [(1, 1), (2, 2)], 'ii': [(1, 2), (2, 3), (3, 3)], 'iii': [(1, 2)], 'iv': [(2, 4)], 'v': [(3, 2)]}
def fits(part, a, b):
    ka, kb = [u[2] for u in a], [u[2] for u in b]
    if part == 'ii': return (sum(ka), sum(kb)) == (3, 3) or (kb[0] == 1 if sum(kb) == 3 else kb == [1, 1])
    if part == 'iii': return ka == [1] and kb == [2] and 'linked' in (a[0][3], b[0][3])
    if part == 'iv': return ka == [2] and kb == [2, 2] and b[1][3] == 'linked'
    if part == 'v': return ka == [1, 2] and kb == [2]
    return True
for part, pats in PAT.items():
    for (l, r) in pats:
        t0 = time.time(); inst = []; meta = []; tot = 0; full = 0; bad = []
        N = 8 if part == 'iv' else 7
        cand = [(a, b) for a in sides(l, N - 2) for b in sides(r, N - 1 - sum(u[0] for u in a)) if fits(part, a, b)]
        tot = len(cand); rnd.shuffle(cand)
        small = [c for c in cand if sum(u[0] for u in c[0] + c[1]) <= 5][:250]; big = [c for c in cand if sum(u[0] for u in c[0] + c[1]) > 5][:25]
        for a, b in small + big:
            n = 1 + sum(u[0] for u in a + b)
            V, E, ms = star(part, a, b, cap=None if n <= 7 else 6000)
            ports = [(x, s) for x in V for s in (-1, 1)]
            if n <= 7: inst.append((ports, ms)); meta.append((a, b))
            elif closes_random(ms, ports, 3000, rnd): bad.append((a, b))
            if n <= 6:
                full += 1; m = -min(V)
                if not flex_bin(n, [tuple(x + m for x in e) for e in E]): bad.append(('full', a, b))
        bad += [t for t, f in zip(meta, flexible_many(inst)) if not f]
        fails += len(bad)
        if part == 'v':
            mix = [(x, y) for x, y in small + big if x[1][3] == 'fixed' and y[0][3] == 'linked']
            print("   (v) with left double not fully linked and right double fully linked: %d of the tested placements" % len(mix))
        print("lem:star(%s) (l,r)=(%d,%d): %d placements, %d+%d built and closed, %d full orders tested, %d failures (%.0fs)" % (part, l, r, tot, len(small), len(big), full, len(bad), time.time() - t0), flush=True)
        for b in bad[:2]: print("   FAIL", [(u[0], u[1], u[2], u[3]) for s in b if not isinstance(s, str) for u in s])

# necessity test: (iii) without a fully linked unit
tot = bad = 0
for a in sides(1, 3):
    for b in sides(2, 3):
        if [u[2] for u in b] == [2] and a[0][3] == b[0][3] == 'fixed' and a[0][0] + b[0][0] <= 5:
            V, E, ms = star('iii', a, b); ports = [(x, s) for x in V for s in (-1, 1)]
            tot += 1; bad += not flexible_many([(ports, ms)])[0]
print("(iii) without a fully linked unit: the construction fails on %d of %d placements" % (bad, tot))

# --- lem:glue
def connected_orders(b):
    al = list(combinations(range(b), 2))
    for c in range(2 ** len(al)): yield [e for i, e in enumerate(al) if c >> i & 1]
def glue(b, v, EB, u):
    """B on 0..b-1 with vertex v, leaf w = b; unit u on the right.  Returns the constructed matchings."""
    d, ED, k, kind, reps = u
    f = lambda x: v if x == 0 else b + x - 1
    edges = {frozenset(e) for e in EB} | {frozenset(map(f, e)) for e in ED}
    out = {}
    for S in ec.all_systems(b + 1, EB + [(v, b)]):
        I = S[b, -1]; Q = [s for s, w in S.items() if w[-1] == b and s != (b, 1)][0]
        if k == 2 and Q == (v, 1): continue
        for U, perm in reps:
            for sw in ((0, 1),) if k == 1 else ((0, 1), (1, 0)):
                W = {p: tuple(map(f, w)) for p, w in U.items()}
                arms = {s: w for s, w in S.items() if s[0] != b}
                for p, w in W.items():
                    if p[0] != 'F': arms[f(p[0]), p[1]] = w
                real = lambda p: (f(p[0]), p[1])
                N = S[v, 1]
                arms[Q] = S[Q][:-2] + W['F', sw[0]]
                a = perm[0]; arms[real(a)] = W[a] + I[2:]
                if k == 2:
                    arms[v, 1] = W['F', sw[1]]; a2 = perm[1]; arms[real(a2)] = W[a2][:-1] + N
                A = check(range(b + d), edges, arms); out[frozenset(frozenset(x) for x in A.items())] = A
    return edges, list(out.values())
t0 = time.time(); inst = []; meta = []; bad = []; full = 0
strong = {}
for d in (1, 2, 3):
    for u in LIB[d]:
        if u[2] == 2 and u[3] == 'linked':
            S = unit_systems(d, u[1], 2)
            ok = flexible_many([(sorted(strong_matching(S[0]), key=str), [strong_matching(U) for U in S])])[0]
            strong[str(u[1])] = ok
print("strong doubles among fully linked doubles:", sum(strong.values()), "of", len(strong))
for b in (2, 3, 4):
    for EB in connected_orders(b):
        for v in range(b):
            if b == 4 and rnd.random() > .3: continue
            if not flex_bin(b + 1, EB + [(v, b)]): continue
            for d in (1, 2, 3):
                for u in LIB[d]:
                    if u[2] == 2 and not (u[3] == 'linked' and strong[str(u[1])]): continue
                    if b + d > 6 and rnd.random() > .1: continue
                    if b + d == 6 and rnd.random() > .4: continue
                    E, ms = glue(b, v, EB, u); n = b + d
                    inst.append((ec.starts(n), ms)); meta.append((b, v, EB, u[:4]))
                    if n <= 6:
                        full += 1
                        if not flex_bin(n, E): bad.append(('full',) + meta[-1])
bad += [m for m, f in zip(meta, flexible_many(inst)) if not f]; fails += len(bad)
print("lem:glue: %d constructed, %d full orders, %d failures (%.0fs)" % (len(inst), full, len(bad), time.time() - t0))
for x in bad[:3]: print("   FAIL", x)
# triangle clause: order B-v, v, D
bad = []; n = 0; one = []
for d in (1, 2, 3):
    for u in LIB[d]:
        nb = sum(1 for e in u[1] if 0 in e)
        E = [(0, 1), (0, 2), (1, 2)] + [tuple(x + 2 for x in e) for e in u[1]]
        ok = flex_bin(3 + d, E)
        if u[2] == 1 and u[3] == 'fixed':
            inner = [(x - 1, y - 1) for x, y in u[1] if x]
            if not (d == 1 or ec.order_flexible(d, inner)[0]): continue
            if nb < 2: one.append((u[1], ok)); continue
        elif u[3] == 'fixed' or (u[2] == 2 and not strong[str(u[1])]): continue
        n += 1
        if not ok: bad.append(u[:4])
fails += len(bad)
print("lem:glue, triangle clause: %d orders, %d failures; with one contact in (i): %d of %d orders not flexible" % (n, len(bad), sum(not o for _, o in one), len(one)))
print("TOTAL FAILURES", fails)
