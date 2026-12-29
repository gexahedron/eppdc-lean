"""Checks the displayed formal sums of parts/A1_large.tex (rays, Delta, delta, Gamma, Phi, K_L, K_R, group tables)."""
from families import *
# Join inventory fragments separated by an aligned line break.
TEX = re.sub(r"\}\\\\\s*&\\qquad\\phantom\{\{\}=\{\}\}\\txt\{", "", TEX)
M = 60


def rng(m): return lambda c: {k: v for k, v in c.items() if k[0] >= 0 and k[1] <= m}
def ray(i, inf=10 ** 9):
    k = i // 2
    return rng(inf)(inv([(ray_a if i % 2 == 0 else ray_b)(k, k + 4)]))
def tails(k): return Counter({(k - 1, k): 1, (k, k + 1): 1, (k - 1, k + 1): 2})
def parse(s, name):
    """signed sum such as 0T+1S-2R or with \\langle a,b\\rangle"""
    out = Counter()
    for sg, a, b, p in re.findall(r"([+-]?)(?:\\langle([^,]+),([^\\]+)\\rangle|([0-9A-Z]{2}))", s):
        x, y = (name(a), name(b)) if a else (name(p[0]), name(p[1]))
        out[min(x, y), max(x, y)] += -1 if sg == "-" else 1
    return {k: v for k, v in out.items() if v}
def eij(s, m):
    out = Counter()
    for sg, i, j in re.findall(r"([+-]?)e_\{(\d)(\d)\}", s): out[int(i), m - int(j)] += -1 if sg == "-" else 1
    return {tuple(sorted(k)): v for k, v in out.items() if v}
def T(c, m): return {tuple(sorted((m - a, m - b))): v for (a, b), v in c.items()}


# reference sum
for m in range(1, 40):
    s = add(*[add(ray(2 * k), ray(2 * k + 1), tails(k)) for k in range(m + 1)])
    assert rng(m)(s) == {(i, j): 2 for j in range(m + 1) for i in range(j)}, m
# heads
for i in range(10, 4 * M):
    k, w = i // 2, lam(i)
    assert w[0] == i and w[-1] == k and sorted(w) == [x for x in range(i + 1) if abs(x - k) != 1]
pref = {r[0].strip("$"): [txt(c)[0] for c in r[1:]] for r in tabulars("lcl:prefixes")}
for H in range(12, 4 * M, 4):
    for x, c in enumerate("TUVW"):
        p = named(pref[c][0 if H == 12 else 1], letters(H)); assert lam(H + x)[:len(p)] == p, (H, c)
Delta = {i: add(inv([lam(i)]), ray(i), sign=(1, -1)) for i in range(10, 4 * M)}
block = TEX.split(r"\begin{lemma}\label{A1:delta}")[1].split(r"\end{align*}")[0]
fm = dict(re.findall(r"\\Delta_([TUVW])&=(.*?)(?:,\\\\|,\n|$)", block, re.S))
assert len(fm) == 4
for H in range(12, 4 * M - 4, 4):
    d = letters(H)
    nm = lambda s: int(s) if s.isdigit() else d[s] if s in d else H + int(s[2:])
    for x, c in enumerate("TUVW"): assert parse(fm[c], nm) == Delta[H + x], (H, c)
    assert add(*[Delta[H + x] for x in range(4)]) == {(0, H - 1): 1, (0, H): 1, (0, H + 3): -1, (0, H + 4): -1}
num = lambda s: int(s)
sm = TEX.split(r"\label{A1:smalldelta}")[1].split(r"\end{equation}")[0]
delta = parse(sm.split("=")[1], num)
b = TEX.split(r"\label{A1:deltaten}")[1].split(r"\end{aligned}")[0].split(r"\\")
assert add(delta, parse(b[0].split(r"\delta")[1], num)) == Delta[10]
assert add(delta, parse(b[1].split(r"\delta")[1], num)) == add(Delta[10], Delta[11])
# rays with centre <= 4
b10 = inv(w for g in BASE[10] for w in g[0]); b12 = inv(w for g in BASE[12] for w in g[0])
low = add(*[add(ray(2 * k), ray(2 * k + 1), rng(99)(tails(k))) for k in range(5)])
assert add(low, delta, sign=(1, -1)) == dict(b10)
t = TEX.split("lists all pairs with non-negative letters on the rays")[1].split(r"\midrule")[1].split(r"\bottomrule")[0]
for k, r in enumerate(t.split(r"\\")[:5]):
    c = r.split("&"); assert int(c[0]) == k
    for x in (0, 1): assert parse("+" + c[1 + x].replace(",", "+").replace("10\\", "10\\").replace("langle0+", "langle0,"), num) == ray(2 * k + x), (k, x)
# Gamma, Phi, central identity, K_L, K_R
Gt = TEX.split(r"\label{A1:gamma}")[1].split(r"\midrule")[1].split(r"\bottomrule")[0].split(r"\\")
Gam = {int(r.split("&")[0]): r.split("&")[1] for r in Gt if r.strip()}
Phi = {int(r[0]): r[3] for r in tabulars("A1:phi")}
Kt = {int(r[0]): [txt(c)[0] if txt(c) else "" for c in r[1:]] for r in tabulars("A1:K") if r != "--"}
def ksum(a, r, m):
    c = Counter()
    for x in a.split(): c[tuple(sorted((int(x[0]), m - int(x[1]))))] += 1
    for x in r.split(): c[tuple(sorted((int(x[0]), m - int(x[1]))))] -= 1
    return {k: v for k, v in c.items() if v}
for m in range(10, 2 * M):
    G = add(rng(m)(add(*[Delta[i] for i in range(10, m + 1)])), delta, sign=(1, -1))
    assert G == eij(Gam[m % 4], m), m
    P = add(inv([lam_star(m)]), inv([lam(m)]), sign=(1, -1))
    assert P == eij(Phi[m % 4], m), m
    assert add(G, T(G, m), P, T(P, m)) == {(0, m): -2}, m
    if m >= 12:
        r = row_r(m)
        neg = add(b12, *[inv([mu(i)]) for i in range(12, m + 1)])
        old = add(b10, tails(5), *[inv([lam(i)]) for i in range(10, m + 1)])
        ch = add(neg, old, sign=(1, -1))
        KL = add(ch, {(0, 1): 1}, {(0, j): 2 for j in range(2, m)})
        assert KL == ksum(Kt[r][0], Kt[r][1], m), (m, KL)
        KR = add(inv(rho(m).values()), inv(reflect(lam(m - j), m) for j in range(m - 9)), {(0, 1): 1}, sign=(1, -1, -1))
        assert KR == ksum(Kt[r][2], Kt[r][3], m), (m, KR)
        assert add(KL, KR) == add(P, T(P, m))
# neighbour lists of the prefixes in a complete group
def nb(ws, small):
    d = defaultdict(list)
    for w in ws:
        for a, b in zip(w, w[1:]):
            s, l = (a, b) if a in "012345" else (b, a)
            assert s in "012345" and l in "XPQRSTUVW"
            d[s].append(l)
    return ["".join(sorted(d[s], key="XPQRSTUVW".index)) for s in small]
t = TEX.split("neighbours in the four old prefixes and in the four new prefixes")[1].split(r"\midrule")[1].split(r"\bottomrule")[0].split(r"\\")
t = [[txt(c)[0] if txt(c) else "" for c in r.split("&")[1:]] for r in t if r.strip()]
for c in range(4): assert nb([txt(LEAF[x][1 + c])[0] for x in "TUVW"], "012345") == [r[c] for r in t], c
for k, w in NG.items(): assert nb(w, "123") == ["QRSTTUVW", "PQRSSTUV", "RRSU"], k
assert [nb(NG[k], "0")[0] for k in ("", "S", "SU", "STU")] == ["RSSTTUUV", "RTTUUV", "RTTV", "RV"]
assert nb(LG["12", "SU"], "012345") == ["SSUU", "QSTTUVVW", "PQRSSTUV", "QRRSTU", "PPQRST", ""]
assert nb(LG["16", "SU"], "012345") == ["SSUU", "QSTTUVVW", "PQRSSTUV", "XPQRRSTU", "XPQRST", "PS"]
for x in "TUVW": assert [txt(LEAF[x][2])[0], txt(LEAF[x][4])[0]] == [LG["12", ""]["TUVW".index(x)], LG["16", ""]["TUVW".index(x)]]
for s in (r"1122334455667789A/2233445566789/334456678/44556/57", "11445667889/22334466778/334455667/44556/57",
          "112233445566778899A/223344556677889AB/334455667789A/445567789/55667/68", "1/223344556677889AAB/334455667789A/445567789/55667/68"):
    assert s in TEX, s
def bars(c):
    rows = defaultdict(str)
    for (a, b), k in sorted(c.items()): rows[a] += "0123456789AB"[b] * k
    return "/".join(rows[i] or "-" for i in range(max(rows) + 1))
assert bars(low) in TEX and bars(inv(w for g in B10[2, ("15",)] for w in g[0])) in TEX
assert bars(add(b10, tails(5), inv([lam(10), lam(11)]))) in TEX and bars(b12) in TEX
print("identities ok (rays, Delta, delta, Gamma, Phi, K_L, K_R for m <= %d; group tables)" % (2 * M - 1))
