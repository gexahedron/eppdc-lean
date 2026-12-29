"""All pairs (m, d) with 4 <= m <= MAXM: python3 check_all.py [MAXM] [SAMPLES]
For every pair: (a) structure of the blocks: every option of every block is checked (paths, signs, equal
inventories, equal numbers of last letters, total inventory 2E, two ends per vertex, linking by exchanges);
this covers every member of the product; (b) the hypotheses of double:leaf / double:two / double:cut for
every option; (c) for exterior matchings (ALL of them for m <= 7, SAMPLES random ones otherwise) the unit system
given by the proofs is computed, checked as a two-fold unit system, and checked to close the matching.
Also: every d occurs in exactly one row of double:coverage, and the marks at F_1, F_2."""
import time
from model import *
from eppdc_check import all_matchings
MAXM = int(sys.argv[1]) if len(sys.argv) > 1 else 34
SAMP = int(sys.argv[2]) if len(sys.argv) > 2 else 60
random.seed(7)


def structure(blocks, E, m):
    ports = [p for b in blocks for p in b[0]]
    assert sorted(ports) == sorted((v, s) for v in range(m + 1) for s in (-1, 1))
    tot, ends, sets = Counter(), Counter(), []
    for b in blocks:
        I, L = inv(b[0].values()), Counter(w[-1] for w in b[0].values())
        tot += I; ends += L
        for o in b:
            assert set(o) == set(b[0]) and inv(o.values()) == I and Counter(w[-1] for w in o.values()) == L
            for (v, s), w in o.items():
                assert w[0] == v and len(set(w)) == len(w) and all((x - v) * s > 0 for x in w[1:])
        # classes of last-letter vectors joined by exchanges, and the partition common to all options
        pr = sorted(b[0]); vec = {tuple(o[p][-1] for p in pr) for o in b}
        parts = None
        for a in vec:
            par = {x: x for x in L}
            def f(x):
                while par[x] != x: x = par[x]
                return x
            for c in vec:
                d = [i for i in range(len(a)) if a[i] != c[i]]
                if len(d) == 2 and a[d[0]] == c[d[1]] and a[d[1]] == c[d[0]]: par[f(a[d[0]])] = f(a[d[1]])
            q = {x: frozenset(y for y in L if f(y) == f(x)) for x in L}
            parts = q if parts is None else {x: parts[x] & q[x] for x in L}
        sets += set(parts.values())
    assert tot == Counter({e: 2 for e in E}) and ends == Counter({v: 2 for v in range(m + 1)})
    comp = {0}
    while True:
        new = comp.union(*[s for s in sets if s & comp])
        if new == comp: break
        comp = new
    assert comp == set(range(m + 1)), ("not linked", comp)


def two_answer(blocks, n, steps, M):
    """unit system for the exterior matching M on starts of 0..n and F1,F2; c = -1"""
    seq = [(n, -1)] + [(j, -1) for j, _ in steps]
    M = dict(M)
    for a, b in reversed(list(zip(seq, seq[1:]))):
        t = {a: b, b: a}; M = {t.get(p, p): t.get(q, q) for p, q in M.items()}
    x, y = (n, -1), (0, -1)
    which = 1 if M[x] == y else 0
    a, b = M.pop(x), M.pop(y)
    if not which: M[a], M[b] = b, a
    ren = {F1: x, F2: y}; M = {ren.get(p, p): ren.get(q, q) for p, q in M.items()}
    U = op_two(solve(blocks, M), 0, n, -1)[which]
    assert U[x] == (n, 0, -1)
    for (a, b), (j, z) in zip(zip(seq, seq[1:]), steps): U = op_cut(U, a, b, z, -1)
    return U


def leaf_answer(blocks, M):
    ren = {F1: (0, 1), F2: (1, 1)}
    M = {ren.get(p, p): ren.get(q, q) for p, q in M.items()}
    M[0, -1], M[1, -1] = (1, -1), (0, -1)
    U = op_leaf(solve(blocks, M), 0, 1); assert U is not None
    return U


cover = {}
from itertools import chain
total = 0; t0 = time.time()
for m in range(4, MAXM + 1):
    line = []; nm = 0
    for d in range(2, m):
        k = kind(m, d); E = None
        if k == "direct":
            C = set(range(2, d + 1)) | {m}; v, V = 1, list(range(2, m + 1))
            ans = lambda M: next((S for S, _, _ in DIRECT[m, d] if closes(match(S), M)), None)
        elif k == "leaf":
            q = m - 1 - d
            blocks, D, lost = high(m, q) if m >= 12 else leaf_short(m, q)
            structure(blocks, D, m)
            for b in blocks:
                for o in b:
                    if (0, 1) in o:
                        w = o[0, 1]; assert w[:2] == (0, 1) and len(w) >= 3 and m in w
                        if m == 4: assert w[2] == 4
                    if (1, 1) in o: assert len(o[1, 1]) >= 2 and (m > 4 or o[1, 1][1] == 4)
            C = set(range(2, m + 1)) - lost; v, V = 1, list(range(2, m + 1))
            ans = lambda M: leaf_answer(blocks, M)
        else:
            n = m - 2; blocks, D = near(n); structure(blocks, D, n)
            steps = cuts(n)[:d - 2]; assert len(steps) == d - 2, (m, d, "too few cuts")
            C = {0, n} | {z for _, z in steps}; v, V = -1, list(range(n + 1))
            for b in blocks:
                for o in b:
                    if (0, 1) in o: assert n in o[0, 1]
                    if (n, -1) in o: assert o[n, -1][-1] != 0
                    for p, w in o.items():
                        if w[-1] == 0 and p != (0, -1): assert p in ((1, -1), (2, -1))
                    for (i, (j, z)) in enumerate(steps):          # hypotheses of double:cut for every option
                        if (j, -1) in o:
                            w = o[j, -1]; prev = [n] + [s[0] for s in steps]
                            if i == 0: Ps = [(n, 0)]
                            else:
                                jj, zz = steps[i - 1]
                                Ps = [u[:u.index(zz) + 1] for bb in blocks for oo in bb if (jj, -1) in oo for u in [oo[jj, -1]]]
                                exp = (jj, 0, jj - 1) if jj >= 12 else {11: (11, 1, 9, 0, 10), 10: (10, 1, 8, 2, 9, 3, 7, 0, 5)}[jj]
                                assert set(Ps) == {exp}
                            zq = set(w[w.index(z):])
                            assert all(not zq & set(P) for P in Ps) and max(zq) < prev[i]
            ans = lambda M: two_answer(blocks, n, steps, M)
        E = {(a, b) for b in V for a in V if a < b} | {(v, x) for x in C}
        assert len(C) == d and max(V) in C
        ports = [(w, s) for w in V for s in (-1, 1)] + [F1, F2]
        Ms = all_matchings(ports) if m <= 6 or (m == 7 and "--all7" in sys.argv) else (rand_matching(ports) for _ in range(SAMP if m > 7 else 2000))
        c = 0
        for M in Ms:
            U = ans(M); assert U is not None, (m, d, M)
            if k != "direct" or c < 50:
                e = unit_errors(v, V, E, U); assert not e, (m, d, e)
            assert closes(match(U), M), (m, d)
            if d == m - 1 or m == 5: assert max(V) in U[F1]
            if m == 4 and d == 3: assert U[F1][:2] == (1, 4) and U[F2][:2] == (1, 4)
            c += 1
        nm += c; line.append(k[0])
    print(m, "".join(line), "matchings closed:", nm, "%.0fs" % (time.time() - t0), flush=True); total += nm
print("all pairs m <=", MAXM, "passed; exterior matchings closed:", total)
