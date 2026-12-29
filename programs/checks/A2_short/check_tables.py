"""(1) every table and explicit word of A2_short.tex: words, signs, inventories, targets;
(2) the hypotheses of the lemmas A2:blocks / A2:concat / A2:sides / A2:inner, exactly as written, for every use."""
from model import *
from eppdc_check import system_errors, terminal_matching, components
N = Counter()
CEIL = {m: (m + 1) // 2 for m in range(6, 12)}


def valid_block(b):
    """Definition A2:block; returns (inventory, end counts)"""
    T = set(b[0])
    invs = []
    for o in b:
        assert set(o) == T
        for (v, s), w in o.items():
            assert VAL[w[0]] == v and len(set(w)) == len(w), w
            assert all((VAL[x] - v) * s > 0 for x in w[1:]), w
            N["words"] += 1
        invs.append((inv(o.values()), Counter(VAL[w[-1]] for w in o.values())))
    assert all(i == invs[0] for i in invs), b
    N["blocks"] += 1
    return invs[0]


def comps(b, idx):
    """vertex classes of the exchange graph of block b at option idx"""
    o, par = b[idx], {}
    def f(x):
        while par.setdefault(x, x) != x: x = par[x]
        return x
    for q in b:
        ch = [s for s in o if o[s][-1] != q[s][-1]]
        if len(ch) == 2 and o[ch[0]][-1] == q[ch[1]][-1] and o[ch[1]][-1] == q[ch[0]][-1]:
            par[f(VAL[o[ch[0]][-1]])] = f(VAL[o[ch[1]][-1]])
    return f


def connects(b, U):
    U = sorted(U)
    for i in range(len(b)):
        f = comps(b, i)
        if len({f(u) for u in U}) > 1:
            return False
    return True


def tau(m):
    t = {}
    for r in rows_after(TEX, r"number $\tau_m(v)$ of words at negative starts"):
        if int(r[0]) == m:
            assert int(r[1]) == CEIL[m]
            for v in r[2].strip("$").split(","): t[int(v)] = 2
            for v in r[3].strip("$").split(","): t[int(v)] = 1
    assert sum(t.values()) == m + 1 and all(t.get(v, 0) + t.get(m - v, 0) == 2 for v in range(m + 1))
    return t


TAU = {m: tau(m) for m in range(6, 12)}


def add(blocks):
    I, E = Counter(), Counter()
    for b in blocks:
        i, e = valid_block(b); I += i; E += e
    return I, E


def link(blocks, sets, V):
    """each set connected by one of the blocks, and the sets link V"""
    for U in sets:
        assert any(connects(b, U) for b in blocks), U
    cls = {v: v for v in V}
    for U in sets:
        U = list(U)
        for u in U:
            a, b = cls[U[0]], cls[u]
            for v in V:
                if cls[v] == b: cls[v] = a
    assert len(set(cls.values())) == 1, sets


def left_side(m, blocks):
    I, E = add(blocks)
    assert set().union(*(b[0] for b in blocks)) == {(v, -1) for v in range(m + 1)}
    assert {v: k for v, k in E.items() if k} == TAU[m], (m, E)
    P = product_block(blocks) if len(blocks) < 6 else None
    assert connects(P, range(CEIL[m] + 1)); N["left sides"] += 1
    return I


def right_side(m, blocks):
    I, E = add(blocks)
    assert set().union(*(b[0] for b in blocks)) == {(v, 1) for v in range(m + 1)}
    assert all(E.get(v, 0) == 2 - TAU[m].get(v, 0) for v in range(m + 1)), (m, E)
    assert connects(product_block(blocks), range(CEIL[m], m + 1)); N["right sides"] += 1
    return I


def refl_inv(I, m): return Counter({(m - b, m - a): k for (a, b), k in I.items()})
def full(V): return Counter({(a, b): 2 for a in V for b in V if a < b})


def minus(I, pairs):
    I = Counter(I)
    for p in pairs:
        I[p] -= 2; assert I[p] >= 0
    return +I


# groups
PAT = {2: ["01", "10"], 3: ["012", "102", "021", "201"], 4: ["0123", "1023", "0213", "2013"]}
RANGE = [(1, 8, 1, 2), (9, 32, 2, 2), (42, 57, 3, 2), (33, 41, 2, 3), (58, 71, 3, 3), (80, 85, 4, 3), (72, 79, 3, 4)]
seen = set()
def is_group(b, j, p):
    assert sorted(b[0]) == [(2 * j + k, -1) for k in range(1, p + 1)]
    assert [[VAL[o[s][-1]] - j for s in sorted(o)] for o in b] == [[int(c) for c in x] for x in PAT[p]], b
for a, z, j, p in RANGE:
    for g in range(a, z + 1):
        i, e = valid_block(GROUPS[g]); is_group(GROUPS[g], j, p); assert i == GROUPINV[g], g; seen.add(g)
assert seen == set(GROUPS) == set(range(1, 86))
print("85 groups: words, target sequences and inventories correct")

# near tables, C_m
INVC = {}
for r in table("A2:tab-invc"): INVC[int(re.search(r"\{(\d+)\}", r[0])[1])] = parse_inv(txt(r[1])[0])
lastinv = dict(re.findall(r"\\txt\{([-0-9/]+)\}&\\text\{for \}m=(\d)", TEX))
for m in range(6, 11):
    I = left_side(m, C[m]); assert I == INVC[m]
    if m < 10:
        is_group(C[m][-1], m // 2 - 1 if m % 2 == 0 else (m - 3) // 2, 2 if m % 2 == 0 else 3)
        assert ["".join(o[s][-1] for s in sorted(o)) for o in C[m][-1]] == NEARTARGETS[m]
        assert any(parse_inv(k) == valid_block(C[m][-1])[0] and int(v) == m for k, v in lastinv.items())
        for o in C[m][-1]: assert len(o[m, -1]) == m + 1
    assert I + refl_inv(I, m) == minus(full(range(m + 1)), [(0, m)])
    right_side(m, [refl(b, m) for b in C[m]])
print("left sides C_6..C_10, inventories and complement property correct")

INVF, INVFP, cur = {}, {}, None
buf = {}
for r in table("A2:tab-invf"):
    if r[0]: m = int(r[0])
    if r[1]: cur = (m, "^+" in r[1])
    buf[cur] = buf.get(cur, "") + txt(r[2])[0]
for (k, m, arg), bl in SIDES.items():
    I = left_side(m, bl)
    if k != "F":
        assert len(bl) - 1 == {6: 2, 7: 2, 8: 3, 9: 3, 10: 3, 11: 4}[m]
    dg = lambda s: [int(x) for x in s if x.isdigit()]
    if k == "F": assert I == parse_inv(buf[m, False]), m
    if k == "P": assert I == minus(INVC[m], [(0, x) for x in range(1, m) if x not in dg(arg)]), (m, arg)
    if k == "D":
        O, J = arg.split(";")
        assert I == minus(INVC[m], [(0, x) for x in dg(O)] + [pair(*p) for p in J.split(",")]), (m, arg)
    if k == "Q": assert I == minus(parse_inv(buf[m, False]), [(1, x) for x in dg(arg)]), (m, arg)
print("inventory rules correct for", Counter(k for k, _, _ in SIDES))
for m in range(6, 12):
    I = right_side(m, FPLUS[m]); assert I == parse_inv(buf[m, True])
    L = Counter({(0, 1): 2}); L += full(range(1, m + 1))
    assert I + parse_inv(buf[m, False]) == L
    for o in product_block(FPLUS[m]):
        assert o[0, 1][:2] == "01" and LET[m] in o[0, 1] and len(o[1, 1]) > 1
print("right sides F_m^+ correct")

# examples in the text
def outsum(*g): return parse_sum("01+12") + sum((GROUPINV[x] for x in g), Counter())
for s, g, ref in (("11445/2233456/345/4", (4, 23), minus(INVC[6], [(0, 2), (0, 3)])),
                  ("1133445/22456/345/4", (5, 27), minus(INVC[6], [(0, 2), (1, 3)])),
                  ("1/22445566/33467/45", (2, 34), minus(parse_inv(buf[7, False]), [(1, 3)]))):
    prose(r"\txt{%s}" % s); assert parse_inv(s) == outsum(*g) == ref
prose("$12+2(13)+34$", "$14+2(15)+16+23+24+25$")
assert GROUPINV[3] == parse_sum("12+2(13)+34") and GROUPINV[13] == parse_sum("14+2(15)+16+23+24+25")
assert parse_inv("14/23") == parse_sum("01+04+12+13")

# small m
def graph_inv(m, Nb): return full(range(1, m + 1)) + Counter({(0, int(x)): 2 for x in Nb})
for (m, Nb), (b, t, ex) in INNER.items():
    I, E = valid_block(b); D = graph_inv(m, Nb)
    assert I == D - parse_sum("01+12+%d%d+%d%d" % (m - 2, m - 1, m - 1, m))
    assert E == Counter({1: 1, m - 1: 1, **{v: 2 for v in range(2, m - 1)}})
    assert connects(b, range(1, m))
    for o, s, e in zip(b, t, ex):
        assert "".join(w[-1] for w in o.values()) == s
        if e:
            for p in e:
                assert any(sorted(x + y for x, y in zip(s, q) if x != y) == sorted([p, p[::-1]]) for q in t), (s, p)
            link([b], [], [0]); 
            c = {v: v for v in range(1, m)}
            for p in e:
                a, z = c[int(p[0])], c[int(p[1])]
                c = {v: a if k == z else k for v, k in c.items()}
            assert len(set(c.values())) == 1
for frag, key in (("01+12+23+34+2(02+03+13+14+24)", (4, "123")),
                  ("01+12+34+45+2(02+03+04+13+14+15+23+24+25+35)", (5, "1234")),
                  ("01+12+23+34+2(13+14+24)", (4, "1")),
                  ("01+12+34+45+2(02+13+14+15+23+24+25+35)", (5, "12")),
                  ("01+12+34+45+2(02+03+13+14+15+23+24+25+35)", (5, "123"))):
    prose(frag); assert parse_sum(frag) == valid_block(INNER[key][0])[0]
for m, k in ((4, "1"),):
    for o in INNER[m, k][0]: assert o[0, 1][:3] == "014" and o[1, 1][:2] == "14"
for m, k in ((4, "123"), (5, "1234")):
    for o in INNER[m, k][0]: assert len(o[0, 1]) == m + 1
bl = five_one(); I, E = add(bl)
assert I == graph_inv(5, "1") and all(E[v] == 2 for v in range(6))
assert parse_sum("13+14+25+34+35+45+2(15+23+24)+01") == valid_block(bl[-1])[0]
link(bl, [{0, 1}, {1, 2}, {2, 3, 4}, {4, 5}], range(6))
for o in bl[-1]: assert o[0, 1][:2] == "01" and "5" in o[0, 1] and len(o[1, 1]) > 1
print("five inner tables and m=5, d=1 correct")

# halving list
H = halving42()
Eg = [p for p, k in graph_inv(4, "13").items()]
for sysm, pairs in H:
    s = {k: tuple(VAL[c] for c in w) for k, w in sysm.items()}
    assert not system_errors(5, Eg, s), system_errors(5, Eg, s)
    A = terminal_matching(s); assert {frozenset(x) for x in A.items()} == set(pairs) and len(set(pairs)) == 5
def halving_hyp(L):
    r = len(L[0]) - 1; assert len(L) == 2 ** r
    for s in range(1, r + 1):
        n = 2 ** (r - s + 1)
        for k in range(0, len(L), n):
            I = L[k:k + n]
            assert all(p[:s - 1] == I[0][:s - 1] for p in I)
            a, b = {p[s - 1] for p in I[:n // 2]}, {p[s - 1] for p in I[n // 2:]}
            assert len(a) == len(b) == 1 and len(a.pop() & b.pop()) == 1
halving_hyp([p for _, p in H])
print("sixteen systems for m=4, d=2 and the halving hypothesis correct")

# ad hoc sides
six = parse_sum("01+2(03+12+15)+14+16+23+24+25+34")
assert six == parse_inv(buf[6, False]) + parse_sum("2(03)") - parse_sum("2(13)")
E6 = Counter({0: 2, 1: 2, 2: 2, 3: 1})
for d in (2, 3):
    A, B1, B2 = sixlow(d)
    for b in (A, B1, B2):
        i, e = valid_block(b); assert e == E6 and i == six + (parse_sum("2(02)") if d == 3 else Counter()), (d, i)
    S = sevenlow(d); assert len(S) == 16
    i = left_side(7, [S])
    assert i == minus(parse_inv(buf[7, False]) + parse_sum("2(03)"), [(1, 3)]) + (parse_sum("2(02)") if d == 3 else Counter())
assert not any(x in {0, 1, 2} for x in valid_block(product_block(FPLUS[6]))[1])
R6 = parse_sum("2(01+02+03+04+13)+05+14+15+16+23+24+25+34"); assert R6 == minus(INVC[6], [(1, 2)])
for b in sixtwo():
    i, e = valid_block(b); assert i == R6 and e == E6
t3 = seventhree(); I, E = add(t3)
assert I == INVC[7] - parse_sum("2(13)+25") == parse_sum("2(01+02+03+04+05+12+14+23)+06+15+16+17+24+26+34+35")
tr = [refl(b, 7) for b in t3]; I2, E2 = add(tr)
assert I + I2 == minus(full(range(8)), [(0, 7), (1, 3), (2, 5), (4, 6)]) and all(E[v] + E2[v] == 2 for v in range(8))
link(t3 + tr, [{0, 1}, {1, 2}, {3, 4, 5}, {6, 7}, {5, 6}, {2, 3, 4}], range(8))
print("ad hoc sides for m=6, 7 correct")
for m, d, O, Nb, J, Jr, R in deletion_rows():
    assert d == len(Nb) and set(Nb) == set(LET[1:m]) - set(O)
    assert sorted(pair(*p) for p in R) == sorted((m - VAL[p[1]], m - VAL[p[0]]) for p in Jr)
    ends = "".join(J + R); assert len(set(ends)) == len(ends) and set(ends) <= set(Nb)
print("deletion table consistent")
print("checked:", dict(N))
