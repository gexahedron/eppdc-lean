"""Main check.  python3 check_families.py [MAX_M]   (default 60)"""
import random, sys
from itertools import combinations, product
from families import *
import eppdc_check as ec
MAX = int(sys.argv[1]) if len(sys.argv) > 1 else 60
random.seed(1)


def exchange_connected(m, F):
    """hypothesis of cor:exchange for the product of the factors: at every choice the exchanges inside
    single factors connect 0..m.  It is enough to test all combinations of alternatives factor by factor:
    each factor alternative has its own set of exchange edges; the union must be connected for every
    combination.  We test the stronger, sufficient and exact condition by taking for each factor
    alternative its partition and joining minima over all combinations (partitions agree in our case)."""
    parts = []
    for alt in F:
        ps = set()
        for A in alt:
            adj = set()
            for B in alt:
                d = [s for s in A if A[s][-1] != B[s][-1]]
                if len(d) == 2 and A[d[0]][-1] == B[d[1]][-1] and A[d[1]][-1] == B[d[0]][-1]:
                    adj.add(tuple(sorted((A[d[0]][-1], A[d[1]][-1]))))
            cl = {}
            def f(x):
                while cl.get(x, x) != x: x = cl[x]
                return x
            for a, b in adj: cl[f(a)] = f(b)
            blocks = defaultdict(set)
            for x in {y for e in adj for y in e}: blocks[f(x)].add(x)
            ps.add(frozenset(frozenset(b) for b in blocks.values()))
        assert len(ps) == 1, "partition depends on the alternative"
        parts += [b for p in ps for b in p]
    comp = {v: v for v in range(m + 1)}
    def f(x):
        while comp[x] != x: x = comp[x]
        return x
    for b in parts:
        b = sorted(b)
        for y in b[1:]: comp[f(y)] = f(b[0])
    return len({f(v) for v in comp}) == 1


count = 0
def verify(fam, E, samples=3):
    global count
    m, F = fam.m, fam.factors()
    # every alternative of a factor: same inventory, same multiset of last letters, all words arms
    for alt in F:
        I, T = inv(alt[0].values()), sorted(w[-1] for w in alt[0].values())
        for A in alt:
            assert inv(A.values()) == I and sorted(w[-1] for w in A.values()) == T
            for (v, sg), w in A.items():
                assert w[0] == v and len(set(w)) == len(w) and all((x - v) * sg > 0 for x in w[1:]), (m, v, sg, w)
                assert all((min(a, b), max(a, b)) in E for a, b in zip(w, w[1:])), (m, v, sg, w)
    # total inventory and last letters of one (hence of every) member
    one = {}
    for alt in F: one.update(alt[0])
    assert len(one) == 2 * m + 2 == sum(len(alt[0]) for alt in F)
    assert inv(one.values()) == {e: 2 for e in E} and Counter(w[-1] for w in one.values()) == {v: 2 for v in range(m + 1)}
    # in addition some members are checked with the common module eppdc_check
    for t in range(samples):
        sysm = {}
        for alt in F: sysm.update(alt[0] if t == 0 else random.choice(alt))
        err = ec.system_errors(m + 1, E, sysm)
        assert not err, (m, err[:5])
    assert exchange_connected(m, F), m
    count += 1


if __name__ == "__main__":
    # boundaries: Lemma A1:bound, inventories, Table A1:inventories, A1:inv-ten, A1:inv-twelve
    ch = "0123456789AB"
    def bars(c):
        rows = defaultdict(str)
        for (a, b), k in sorted(c.items()): rows[a] += ch[b] * k
        return "/".join(rows[i] or "-" for i in range(max(rows) + 1))
    def unbars(s):
        c = Counter()
        for i, r in enumerate(s.split("/")):
            for x in r.replace("-", ""): c[i, DIG[x]] += 1
        return c
    for size, D, lab in ((10, B10, "A1:inv-ten"), (12, B12, "A1:inv-twelve")):
        tot0 = inv(w for g in BASE[size] for w in g[0])
        rows = {}
        for r in tabulars(lab):
            z = "" if r[0] == "---" else r[0]
            rows[int(z) if size == 10 else z, tuple(re.findall(r"[0-9AB]{2}", r[1]))] = [txt(c)[0] for c in r[2:]]
        assert set(rows) == set(D)
        for key, gs in D.items():
            for g in gs:
                for alt in g:
                    assert inv(alt) == inv(g[0])
                    for w in alt: assert max(w) == w[0] and len(set(w)) == len(w)
            assert [bars(inv(g[0])) for g in gs[-3:]] == rows[key], key
            tot = inv(w for g in gs for w in g[0])
            ch2 = {(0, x): (-2 if size == 10 else 2) for x in (DLIST[:key[0]] if size == 10 else map(int, key[0]))}
            for j in key[1]: ch2[pair(j)] = -2
            assert add(tot, tot0, sign=(1, -1)) == ch2, key
        col = {int(r[0]): (txt(r[1]), txt(r[2])) for r in tabulars("A1:inventories")}
        s = bars(tot0).split("/")
        for i in range(6):
            t = col[i][0 if size == 10 else 1]
            assert (t[0] if t else "") == (s[i] if i < len(s) else "")
    print("boundaries:", len(B10), "+", len(B12), "sets, inventories as in the tables")
    # the two basic families and all variations
    for m in range(10, MAX + 1):
        fam = fam_N(m); verify(fam, edges_N(m), 10)
        F = fam.factors()
        assert all(set(A[0, 1]) == set(range(m + 1)) for alt in F for A in alt if (0, 1) in A)
    print("N_m: 10..%d ok" % MAX)
    for m in range(12, MAX + 1):
        fam = fam_L(m); verify(fam, edges_L(m), 10)
        for alt in fam.factors():
            for A in alt:
                if (0, 1) in A: assert A[0, 1][:2] == (0, 1) and m in A[0, 1] and m - 1 not in A[0, 1]
                if (1, 1) in A: assert len(A[1, 1]) > 1
                if (m, -1) in A: assert 0 not in A[m, -1]
        verify(fam_L(m, extra=True), edges_L(m, extra=True), 10)
    print("L_m and L_m + 0(m-1): 12..%d ok" % MAX)
    # Lemma A1:available, random and systematic parameters
    J0 = [J for (s, J) in B10 if s == 0]
    for m in range(10, min(MAX, 44) + 1):
        G = complete_groups(m); assert len(G) == max(0, (m - 11) // 4)
        for (s, J), Jr in product(B10, J0):
            lost = {H: random.choice(["", "S", "SU", "STU"]) for H in G}
            Q = [k for k in range(5, m - 4) if random.random() < .5]
            Q = [k for k in Q if tuple(sorted((m-k-1, m-k+1))) not in map(pair, Jr) and (k-1, k+1) not in map(pair, J)]
            if {pair(j) for j in J} & {tuple(sorted(m - x for x in pair(j))) for j in Jr}: continue
            a = dict(s=s, J=J, Jr=Jr, lost=lost, Q=Q); verify(fam_N(m, **a), edges_N(m, **a), 2)
        if m >= 12:
            for (Z, J), Jr in product(B12, J0):
                gr = [H for H in G if random.random() < .5]
                Q = [k for k in range(6, m - 4) if random.random() < .5]
                Q = [k for k in Q if tuple(sorted((m-k-1, m-k+1))) not in map(pair, Jr)]
                a = dict(Z=Z, J=J, Jr=Jr, groups=gr, Q=Q); verify(fam_L(m, **a), edges_L(m, **a), 2)
        for H in G:
            for c in ("S", "SU", "STU"): verify(fam_N(m, lost={H: c}), edges_N(m, lost={H: c}), 1)
            verify(fam_L(m, groups=[H]), edges_L(m, groups=[H]), 1)
    print("variations ok; families verified:", count)
