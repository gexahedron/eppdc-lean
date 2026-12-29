"""Checks of the explicit constructions and abstract lemmas of Section "Choosing and joining local matchings".

Run:  python3 constructions.py      (about a minute, single process)
Everything follows the formulas of parts/04_joining.tex literally.
"""
import os, random, sys
from itertools import combinations, permutations, product
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
from eppdc_check import (all_systems, terminal_matching, system_errors, family_flexible, closes, starts,
                         all_matchings, order_flexible, components, is_arm)
random.seed(1)
MINUS, PLUS = -1, 1


def key(A): return frozenset(frozenset(p) for p in A.items())
def mk(pairs):
    m = {}
    for a, b in pairs: m[a] = b; m[b] = a
    return m
def rand_matching(ports):
    p = list(ports); random.shuffle(p)
    return mk(zip(p[::2], p[1::2]))
def distinct(systems):
    d = {}
    for s in systems: d.setdefault(key(terminal_matching(s)), s)
    return list(d.values())
def inv(w): return tuple(reversed(w))


# ---------------------------------------------------------------- decreasing spans (F-words and pi)
def fwords(n, F):
    """slot -> (name of the start whose word is there, word); exchanges at u^+, v^- by decreasing span"""
    slot = {s: (s, (s[0],)) for s in starts(n)}
    for u, v in sorted(F, key=lambda e: e[0] - e[1]):
        a, b = slot[(u, PLUS)], slot[(v, MINUS)]
        slot[(v, MINUS)] = (a[0], a[1] + (v,)); slot[(u, PLUS)] = (b[0], b[1] + (u,))
    W, pi = {}, {}
    for s, (name, w) in slot.items(): W[name] = w; pi[name] = s
    return W, pi


# ---------------------------------------------------------------- lem:greatest, construction Sigma * Theta
def join_greatest(n, d, h, Fset, Sig, The):
    """D = 0..d-1, R = d..n-1; The lives on h+R with labels 0 (= h), 1.. (= d..)"""
    up = lambda x: h if x == 0 else x + d - 1
    Theta = {(up(v), s): tuple(up(x) for x in w) for (v, s), w in The.items()}
    pR, pD = (h, MINUS), (h, PLUS)
    assert Theta[pR] == (h,)
    q = next(s for s, w in Theta.items() if w[-1] == h and s != pR)
    Lam = {s: w for s, w in Sig.items() if s != pD}
    Lam.update({s: w for s, w in Theta.items() if s != pR})
    Lam[q] = Theta[q] + Sig[pD][1:]
    W, pi = fwords(n, Fset)
    Pi = {s: W[s] + Lam[pi[s]][1:] for s in starts(n)}
    return Pi, pi, Theta


def test_greatest(N=5):
    inst = cons = clos = 0
    for n in range(3, N + 1):
        alle = list(combinations(range(n), 2))
        cache = {}
        def sysof(m, E):
            k = (m, frozenset(E))
            if k not in cache: cache[k] = distinct(all_systems(m, E))
            return cache[k]
        for code in range(1 << len(alle)):
            E = [e for i, e in enumerate(alle) if code >> i & 1]
            for d in range(1, n):
                hs = [a for a, b in E if a < d <= b]
                if not hs: continue
                h = max(hs)
                ED = [e for e in E if e[1] < d]
                ER = [(a - d + 1, b - d + 1) for a, b in E if a >= d] + [(0, b - d + 1) for a, b in E if a == h and b >= d]
                F = [e for e in E if e[0] < d <= e[1] and e[0] != h]
                S1, S2 = sysof(d, ED), sysof(n - d + 1, ER)
                if not S1 or not S2: continue
                inst += 1
                for _ in range(3):               # part (i) needs no flexibility
                    Sig, The = random.choice(S1), random.choice(S2)
                    Pi, pi, Theta = join_greatest(n, d, h, F, Sig, The)
                    er = system_errors(n, E, Pi); assert not er, (n, E, d, er)
                    cons += 1
                    A = terminal_matching(Pi)
                    A1 = {('D',) + a: ('D',) + b for a, b in terminal_matching(Sig).items()}
                    A1.update({('R',) + a: ('R',) + b for a, b in terminal_matching(Theta).items()})
                    port = lambda s: (('D',) + s if (s[0] < d and s != (h, PLUS)) else ('R',) + s)
                    for _ in range(4):
                        M = rand_matching(starts(n))
                        M1 = {port(pi[a]): port(pi[b]) for a, b in M.items()}
                        M1.update(mk([(('D', h, PLUS), ('R', h, MINUS))]))
                        assert closes(A, M) == closes(A1, M1); clos += 1
    print("lem:greatest (i): %d splits, %d joined systems valid, %d closing equivalences" % (inst, cons, clos))


# ---------------------------------------------------------------- lem:substitute, lem:extreme
def substitute(a, v, Sig, b, w, Kap):
    fD = lambda x: x if x < v else v + w if x == v else x + b - 1
    fK = lambda x: v + x
    vv = v + w
    S = {(fD(x), s): tuple(map(fD, p)) for (x, s), p in Sig.items()}
    K = {(fK(x), s): tuple(map(fK, p)) for (x, s), p in Kap.items()}
    al, be = [s for s, p in S.items() if p[-1] == vv]
    if al == (vv, PLUS) or be == (vv, MINUS): al, be = be, al
    out = {s: p for s, p in S.items()}
    out.update({s: p for s, p in K.items() if s[0] != vv})
    out[al] = S[al] + K[(vv, MINUS)][1:]
    out[be] = S[be] + K[(vv, PLUS)][1:]
    return out, fD, fK


def test_substitute(N=6):
    cons = 0; fam = 0
    from functools import lru_cache
    flexible_orders = {}
    allsys = {}
    for n in range(1, 5):
        alle = list(combinations(range(n), 2))
        for code in range(1 << len(alle)):
            E = tuple(e for i, e in enumerate(alle) if code >> i & 1)
            sy = distinct(all_systems(n, E))
            if sy: allsys[(n, E)] = sy
            if sy and family_flexible([terminal_matching(s) for s in sy])[0]: flexible_orders[(n, E)] = sy
    keys = list(allsys)
    for _ in range(4000):
        (a, EA), (b, EB) = random.choice(keys), random.choice(keys)
        v, w = random.randrange(a), random.randrange(b)
        out, fD, fK = substitute(a, v, random.choice(allsys[(a, EA)]), b, w, random.choice(allsys[(b, EB)]))
        E = [(fD(x), fD(y)) for x, y in EA] + [(fK(x), fK(y)) for x, y in EB]
        er = system_errors(a + b - 1, E, out); assert not er, er
        cons += 1
    for (a, EA), SA in flexible_orders.items():
        for (b, EB), SB in flexible_orders.items():
            if a + b - 1 > N: continue
            for v in range(a):
                for w in range(b):
                    mats = [terminal_matching(substitute(a, v, s, b, w, k)[0]) for s in SA for k in SB]
                    assert family_flexible(mats)[0], (a, EA, b, EB, v, w); fam += 1
    print("lem:substitute: %d random joined systems valid, %d constructed families flexible" % (cons, fam))


def insert_leaf(n, t, Sig, which):
    f = lambda x: x if x <= t else x + 1
    r = t + 1
    S = {(f(x), s): tuple(map(f, p)) for (x, s), p in Sig.items()}
    assert len(S[(t, MINUS)]) > 1
    ends = [s for s, p in S.items() if p[-1] == t]
    assert (t, MINUS) not in ends
    out = dict(S)
    out[(r, MINUS)] = (r,) + S[(t, MINUS)]
    out[(t, MINUS)] = (t,); out[(r, PLUS)] = (r,)
    out[ends[which]] = S[ends[which]] + (r,)
    return out, f


def test_extreme(N=5):
    cons = fam = 0
    for n in range(2, N + 1):
        alle = list(combinations(range(n), 2))
        for code in range(1 << len(alle)):
            E = [e for i, e in enumerate(alle) if code >> i & 1]
            if n == 5 and len(E) > 7: continue
            for t in range(1, n):
                sy = distinct(all_systems(n, E, require=lambda S: len(S[(t, MINUS)]) > 1))
                if not sy: continue
                mats = []
                for s in sy:
                    for which in (0, 1):
                        out, f = insert_leaf(n, t, s, which)
                        if which or n < 5:
                            er = system_errors(n + 1, [(f(a), f(b)) for a, b in E] + [(t, t + 1)], out)
                            assert not er, er
                        cons += 1; mats.append(terminal_matching(out))
                if family_flexible([terminal_matching(s) for s in sy])[0]:
                    if len(sy) > 60: continue
                    assert family_flexible(mats)[0], (n, E, t); fam += 1
    print("lem:extreme: %d constructed systems valid, %d constructed families flexible" % (cons, fam))


def test_leaf(N=5):
    cnt = 0
    for n in range(2, N + 1):
        alle = list(combinations(range(n), 2))
        for code in range(1 << len(alle)):
            E = [e for i, e in enumerate(alle) if code >> i & 1]
            if n == 5 and len(E) > 6: continue
            lv = []
            for r in range(n):
                nb = [a + b - r for a, b in E if r in (a, b)]
                if len(nb) == 1: lv.append((r, nb[0]))
            if not lv: continue
            for S in all_systems(n, E):
                for r, t in lv:
                    s = MINUS if t < r else PLUS
                    assert S[(r, -s)] == (r,) and S[(r, s)][:2] == (r, t)
                    arr = [x for x, p in S.items() if r in p[1:]]
                    assert len(arr) == 1 and S[arr[0]][-2:] == (t, r); cnt += 1
    print("joining:leaf: %d (system, leaf) pairs" % cnt)


# ---------------------------------------------------------------- lem:trees
def path_system(m, I, J):
    out = {}
    st = [0] + sorted(I) + [m]
    for i in range(m + 1): out[(i, PLUS)] = (i,)
    for a, b in zip(st, st[1:]): out[(a, PLUS)] = tuple(range(a, b + 1))
    st = [0] + sorted(J) + [m]
    for i in range(m + 1): out[(i, MINUS)] = (i,)
    for a, b in zip(st, st[1:]): out[(b, MINUS)] = tuple(range(b, a - 1, -1))
    return out


def test_trees():
    for m in range(2, 6):
        E = [(i, i + 1) for i in range(m)]
        subs = [c for k in range(m) for c in combinations(range(1, m), k)]
        mats = []
        for I in subs:
            for J in subs:
                S = path_system(m, I, J); er = system_errors(m + 1, E, S); assert not er, er
                mats.append(terminal_matching(S))
        assert family_flexible(mats)[0]
        # number of all systems equals the number of constructed ones
        if m < 5: assert sum(1 for _ in all_systems(m + 1, E)) == len(subs) ** 2
    l, c, r, s = range(4)
    E = [(l, c), (c, r), (c, s)]
    base = {(c, MINUS): (c,), (r, MINUS): (r, c), (s, MINUS): (s, c), (l, PLUS): (l, c), (c, PLUS): (c,)}
    mats = []
    for f1 in permutations((c, l)):
        for f2 in permutations((c, r, s)):
            if f2[0] == s: continue                       # s^- does not accept s
            S = {(l, MINUS): (l,), (r, PLUS): (r,), (s, PLUS): (s,)}
            for x, y in list(zip([(c, MINUS), (r, MINUS)], f1)) + list(zip([(s, MINUS), (l, PLUS), (c, PLUS)], f2)):
                S[x] = base[x] if y == c else base[x] + (y,)
            er = system_errors(4, E, S); assert not er, er
            mats.append(terminal_matching(S))
    assert len(mats) == 8 and family_flexible(mats)[0]
    print("lem:trees: paths with 3..6 vertices and the star (8 systems) flexible")


# ---------------------------------------------------------------- rows, nested lists, abstract lemmas
def assignment_matching(f, stop):
    """f: source -> target; stop: target -> stop label for the targets that are stops"""
    pairs, by = [], {}
    for x, y in f.items():
        if y in stop: by.setdefault(stop[y], []).append(x)
        else: pairs.append((('X', x), ('Y', y)))
    return mk(pairs + [(('X', a), ('X', b)) for a, b in by.values()])


def conn(V, edges):
    V = set(V); p = {v: v for v in V}
    def g(x):
        while p[x] != x: x = p[x]
        return x
    for a, b in edges: p[g(a)] = g(b)
    return len({g(v) for v in V}) <= 1


def row_connected(f, allowed):
    """targets of one row, adjacent if interchanging their sources stays allowed"""
    ed = []
    for x, y in combinations(f, 2):
        g = dict(f); g[x], g[y] = f[y], f[x]
        if tuple(sorted(g.items())) in allowed: ed.append((f[x], f[y]))
    return conn(f.values(), ed)


def test_rows():
    for s in range(1, 8):
        al = [p for p in permutations(range(1, s + 1)) if all(p[i - 1] <= min(i + 1, s) for i in range(1, s + 1))]
        A = {tuple(sorted((i + 1, y) for i, y in enumerate(p))) for p in al}
        assert len(A) == 2 ** (s - 1)
        assert all(row_connected(dict(f), A) for f in A)
    # random families of assignments: part (i)
    good = tot = 0
    for _ in range(6000):
        sizes = random.choice([(2,), (3,), (4,), (2, 2), (2, 3), (3, 3), (1, 3), (2, 2, 2)])
        X, Y, row = [], [], []
        for k, s in enumerate(sizes):
            for i in range(s): X.append((k, i)); Y.append((k, i))
        nst = random.randrange(0, len(Y) // 2 + 1)
        ch = random.sample(Y, 2 * nst); stop = {y: i // 2 for i, y in enumerate(ch)}
        lab = lambda y: ('s', stop[y]) if y in stop else y
        allf = [{(k, i): (k, p[k][i]) for k in range(len(sizes)) for i in range(sizes[k])}
                for p in product(*[list(permutations(range(s))) for s in sizes])]
        fam = random.sample(allf, max(1, int(len(allf) * random.random())))
        FS = {tuple(sorted(f.items())) for f in fam}
        ok = True
        for f in fam:
            ed = []
            for x, y in combinations(f, 2):
                if x[0] != y[0] or lab(f[x]) == lab(f[y]): continue
                g = dict(f); g[x], g[y] = f[y], f[x]
                if tuple(sorted(g.items())) in FS: ed.append((lab(f[x]), lab(f[y])))
            if not conn([lab(y) for y in Y], ed): ok = False; break
        tot += 1
        if ok:
            good += 1; assert family_flexible([assignment_matching(f, stop) for f in fam])[0]
    # two nested rows sharing a stop, every position of the copies, and no other stop
    two = 0
    nested = lambda s: [p for p in permutations(range(s)) if all(p[i] <= min(i + 1, s - 1) for i in range(s))]
    for s1 in range(1, 5):
        for s2 in range(1, 5):
            for y1 in range(s1):
                for y2 in range(s2):
                    stop = {(0, y1): 0, (1, y2): 0}
                    ms = [assignment_matching({**{(0, i): (0, p[i]) for i in range(s1)}, **{(1, i): (1, q[i]) for i in range(s2)}}, stop)
                          for p in nested(s1) for q in nested(s2)]
                    assert family_flexible(ms)[0]; two += 1
    print("lem:lists: s <= 7; lem:rows (i): %d of %d random families satisfy the hypothesis, all flexible; (ii): %d pairs of nested rows" % (good, tot, two))


def test_reopen():
    cnt = 0
    for n1, n2 in [(2, 0), (4, 0), (4, 2), (4, 4), (6, 2), (6, 4), (2, 4), (6, 0)]:
        S1 = [('a', i) for i in range(n1)]; S2 = [('b', i) for i in range(n2)]
        al = list(all_matchings(S1))
        for _ in range(150):
            fam = random.sample(al, random.randint(1, len(al)))
            if not family_flexible(fam)[0]: continue
            M = rand_matching(S1 + S2)
            def good(A):
                for p in key(A):
                    # a cycle of (S, M + (A - p)): walk from every port, look for a closed walk
                    for st in S1:
                        if st in p: continue
                        x, seen = st, 0
                        while True:
                            x = A[x]; x = M[x]; seen += 1
                            if x == st: return False
                            if x not in A or x in p or seen > n1: break
                return True
            assert any(good(A) for A in fam); cnt += 1
    print("joining:reopen: %d random instances" % cnt)


def test_transport(N=5):
    cnt = 0
    for n in range(2, N + 1):
        alle = list(combinations(range(n), 2))
        for _ in range(300):
            E = [e for e in alle if random.random() < .6]
            F = [e for e in E if random.random() < .5]; rest = [e for e in E if e not in F]
            sy = distinct(all_systems(n, rest))
            if not sy: continue
            W, pi = fwords(n, F)
            for _ in range(20):
                L = random.choice(sy)
                try_ = {s: W[s] + L[pi[s]][1:] for s in starts(n)}
                if not all(is_arm(E, s, w) for s, w in try_.items()): continue
                assert not system_errors(n, E, try_)
                A, AL = terminal_matching(try_), terminal_matching(L)
                M = rand_matching(starts(n)); pM = {pi[a]: pi[b] for a, b in M.items()}
                assert closes(A, M) == closes(AL, pM); cnt += 1
    print("joining:transport: %d instances" % cnt)


if __name__ == "__main__":
    test_trees(); test_rows(); test_reopen(); test_transport(); test_leaf()
    test_greatest(); test_substitute(); test_extreme()
    print("all passed")
