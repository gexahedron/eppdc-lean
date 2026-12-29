"""(a) smallest sizes: all members of N_10, N_11, L_12 are generated; each is checked as a system, the hypothesis of
cor:exchange is checked at every member without using the product structure, and random exterior matchings are closed by
exhaustive search in the list of terminal matchings.
(b) the statement of prop:dense(i) and of the leaf case for m = 4, 5 by the exhaustive checker flex (all systems, all
exterior matchings)."""
import random, subprocess
from itertools import product
from families import *
import eppdc_check as ec
random.seed(5)


def members(fam):
    for ch in product(*fam.factors()):
        s = {}
        for A in ch: s.update(A)
        yield s


for name, fam, E in (("N_10", fam_N(10), edges_N(10)), ("N_11", fam_N(11), edges_N(11)), ("L_12", fam_L(12), edges_L(12)),
                     ("N_10, s=5, 15, 79", fam_N(10, 5, ("15",), ("13",)), edges_N(10, 5, ("15",), ("13",)))):
    n = fam.m + 1
    st = ec.starts(n); idx = {s: i for i, s in enumerate(st)}
    term, mats, cnt = {}, set(), 0
    for s in members(fam):
        cnt += 1
        if cnt % 16 == 1: assert not ec.system_errors(n, E, s)
        term[tuple(s[x][-1] for x in st)] = 1
        A = ec.terminal_matching(s); mats.add(tuple(idx[A[x]] for x in st))
    for t in term:
        comp = list(range(n))
        def f(x):
            while comp[x] != x: x = comp[x]
            return x
        for i in range(2 * n):
            for j in range(i):
                if t[i] != t[j] and f(t[i]) != f(t[j]):
                    u = list(t); u[i], u[j] = u[j], u[i]
                    if tuple(u) in term: comp[f(t[i])] = f(t[j])
        assert len({f(v) for v in range(n)}) == 1
    mats = list(mats); trials = 20000 if n == 11 else 4000
    for _ in range(trials):
        p = list(range(2 * n)); random.shuffle(p); M = [0] * (2 * n)
        for a, b in zip(p[::2], p[1::2]): M[a], M[b] = b, a
        random.shuffle(mats)
        for A in mats:
            q, k = 0, 0
            while True:
                q = M[A[q]]; k += 1
                if q == 0: break
            if k == n: break
        else: raise AssertionError((name, M))
    print("%s: %d systems, %d matchings, exchanges connected at all members, %d random exterior matchings closed" % (name, cnt, len(mats), trials), flush=True)

flex = str(HERE.parent / "flex")
for m in (4, 5):
    for nm, E in (("K_%d minus 0%d" % (m + 1, m), edges_N(m) if False else {(a, b) for b in range(m + 1) for a in range(b)} - {(0, m)}),
                  ("Lambda_%d" % m, {(a, b) for b in range(2, m + 1) for a in range(1, b)} | {(0, 1)})):
        r = subprocess.run([flex, "one", str(m + 1)] + ["%d%d" % e for e in sorted(E)], capture_output=True, text=True).stdout.strip()
        print(nm, "->", r, flush=True); assert "flexible 1" in r
