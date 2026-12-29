"""Constructions of parts/A3_double.tex.  All tables of that section are parsed from the saved file;
words that occur in running text are typed once here and `prose` asserts that they are in the file.
The basic systems come from ../A1_large/families.py and ../A2_short/model.py, which parse the saved
parts A1_large.tex and A2_short.tex.

A block is a list of options, an option is a dict port -> word (tuple).  Ports are (v,-1), (v,+1) and
('F',1), ('F',2).  Base(m, d) returns the pieces of the double system for the pair (m, d)."""
import re, sys, importlib.util, random
from collections import Counter
from itertools import product
from pathlib import Path
HERE = Path(__file__).resolve().parent
CH = HERE.parent
sys.path.insert(0, str(CH)); sys.path.insert(0, str(CH / "A1_large"))
import families as A1                                             # noqa
_s = importlib.util.spec_from_file_location("a2model", CH / "A2_short" / "model.py")
A2 = importlib.util.module_from_spec(_s); _s.loader.exec_module(A2)
TEX = (CH.parent / "parts" / "A3_double.tex").read_text()
FLAT = "".join(TEX.split())
VAL = {c: i for i, c in enumerate("0123456789AB")}
F1, F2 = ("F", 1), ("F", 2)


def prose(*fs):
    for f in fs: assert "".join(f.split()) in FLAT, "not in the tex: " + f


def W(s): return tuple(VAL[c] for c in s)
def txt(c): return re.findall(r"\\txt\{([^}]*)\}", c)


def table(tag, k=1, label=True):
    """rows of the k-th tabular after a tag, cells normalised; '--' marks a midrule"""
    tag = (r"\tabletitle{%s}" % tag) if label else tag
    t = re.split(r"\s+".join(map(re.escape, tag.split())), TEX, maxsplit=1)[1]
    for _ in range(k):
        t = t.split(r"\begin{tabular}", 1)[1]; body, t = t.split(r"\end{tabular}", 1)
    body = body.split(r"\midrule", 1)[1].split(r"\bottomrule")[0].replace(r"\addlinespace", "")
    out = []
    for i, p in enumerate(body.split(r"\midrule")):
        if i: out.append("--")
        out += [[" ".join(c.split()) for c in r.split("&")] for r in p.split(r"\\") if r.strip()]
    return out


def inv(ws):
    c = Counter()
    for w in ws:
        for a, b in zip(w, w[1:]): c[min(a, b), max(a, b)] += 1
    return c


def neg(s): return {(VAL[w[0]], -1): W(w) for w in s.split()}
def tup(block): return [{k: W(v) for k, v in o.items()} for o in block]


# ------------------------------------------------------------------ large m, high degrees
GROUPS = {}
_c = None
for r in table("double:t-groups"):
    if r == "--": continue
    if r[0]: _c = "12" if r[0] == "$12$" else "16"
    GROUPS[_c, "" if r[1] == "---" else "TV"] = [txt(c)[0] for c in r[2:]]
X = {}
_r = [r for r in table(r"For $0\le\delta\le7$ let $X_\delta$", label=False)][0]
for _d, c in enumerate(_r[1:]): X[_d] = [VAL[x] for x in (txt(c)[0] if txt(c) else "")]
PART, LAST = {}, {}
for r in table("double:t-low"):
    if r == "--": continue
    if r[0]: _c = r[0]; PART[_c], LAST[_c] = [], []
    PART[_c].append(r[2]); LAST[_c].append(txt(r[3])[0])


def part3(p, q):
    out = []
    for row in PART["III"]:
        s = re.sub(r"\$\\mathsf p\$\\txt\{(\d+)\}", lambda m: r"\txt{%s}" % (p + m.group(1)), row)
        s = s.replace(r"$\mathsf q$", r"\txt{%s}" % q)
        assert "mathsf" not in s
        out.append(neg(" ".join(txt(s))))
    return out


def part(n): return [neg(txt(r)[0]) for r in PART[n]]


prose(r"$(\mathsf p,\mathsf q)=(\txt{7126},\txt{81})$ or $(\txt{8126},\txt{71})$",
      r"$(\mathsf p,\mathsf q)=(\txt{726},\txt{81})$ and part V",
      r"$(\mathsf p,\mathsf q)=(\txt{826},\txt{721})$ and part VI",
      r"$(\mathsf p,\mathsf q)=(\txt{726},\txt{821})$ or $(\txt{826},\txt{721})$, and we use part VII",
      "For $\\delta=1$ and $\\delta=2$ we use the parts I and II", "For $\\delta=3$ we use the parts II and IV")


def grp(g): return [{(w[0], -1): w for w in alt} for alt in g]
B12 = [grp(g) for g in A1.BASE[12]]           # L0; L1,L2; L3,4; L5,6; L7,8; L9..11
B10 = [grp(g) for g in A1.BASE[10]]


def boundary(delta):
    """list of independent factors"""
    com = B12[:2]
    if delta == 0: return list(B12)
    if delta == 1: return com + [part("I"), B12[4], B12[5]]
    if delta == 2: return com + [part("II"), B12[4], B12[5]]
    if delta == 3: return com + [part("II"), B12[4], part("IV")]
    if delta in (4, 5):
        return com + [part3("7126", "81") + part3("8126", "71"), B12[5] if delta == 4 else part("IV")]
    if delta == 6:
        j = [{**a, **b} for a in part3("726", "81") for b in part("V")]
        return com + [j + [{**a, **b} for a in part3("826", "721") for b in part("VI")]]
    return com + [part3("726", "821") + part3("826", "721"), part("VII")]


def gg(m): return (m - 11) // 4


def high(m, q):
    """blocks and edge set of the systems on Lambda_m - {1x: x in X}, |X| = q"""
    g = gg(m); t = min(g, q // 2); delta = q - 2 * t
    assert 0 <= delta <= 7
    F = A1.fam_L(m)
    lost = set(X[delta])
    for H in A1.complete_groups(m)[:t]:
        d = A1.letters(H); c = "12" if H == 12 else "16"
        for i in range(4):
            F.heads[H + i, -1] = A1.repl(F.heads[H + i, -1], A1.named(GROUPS[c, ""][i], d), A1.named(GROUPS[c, "TV"][i], d))
        lost |= {d["T"], d["V"]}
    assert len(lost) == q and m not in lost
    left = boundary(delta)
    F.left = []
    blocks = left + F.factors()
    E = {(a, b) for b in range(2, m + 1) for a in range(1, b)} | {(0, 1)}
    return blocks, E - {(1, x) for x in lost}, lost


# ------------------------------------------------------------------ short m with a leaf
SPECIAL = {}
for r in table("double:t-special"):
    if r == "--" or r[0]: 
        if r == "--": continue
        _c = (int(r[0]), txt(r[1])[0]); SPECIAL[_c] = [[]]
        _k = 0
    w = neg(txt(r[2])[0])
    if SPECIAL[_c][-1] and set(SPECIAL[_c][-1][0][0]) != set(w): SPECIAL[_c].append([])
    SPECIAL[_c][-1].append((w, txt(r[3])[0], txt(r[4])[0] if len(r) > 4 and txt(r[4]) else None))
prose(r"(R_1,R_0)=(\txt{1726354},\txt{0142735})\quad\text{or}\quad(\txt{142735},\txt{01726354})")
SEVEN = [{(1, 1): W("1726354"), (0, 1): W("0142735")}, {(1, 1): W("142735"), (0, 1): W("01726354")}]


def leaf_short(m, q):
    E = {(a, b) for b in range(2, m + 1) for a in range(1, b)} | {(0, 1)}
    if m == 4:
        bl = [A2.OUTER, A2.refl(A2.OUTER, 4), A2.INNER[4, "1"][0]]; assert q == 0
        return [tup(b) for b in bl], E, set()
    if m == 5:
        assert q == 0
        return [tup(b) for b in A2.five_one()], E, set()
    right = [tup(b) for b in A2.FPLUS[m]]
    if q == 0: return [tup(b) for b in A2.SIDES["F", m, ""]] + right, E, set()
    ys = [k[2] for k in A2.SIDES if k[0] == "Q" and k[1] == m and len(k[2]) == q]
    if ys:
        assert len(ys) == 1
        return [tup(b) for b in A2.SIDES["Q", m, ys[0]]] + right, E - {(1, VAL[y]) for y in ys[0]}, {VAL[y] for y in ys[0]}
    (k,) = [k for k in SPECIAL if k[0] == m and len(k[1]) == q]
    if m == 7: right = right[:-1] + [SEVEN]
    Y = {VAL[y] for y in k[1]}
    return [tup(A2.OUTER)] + [[o[0] for o in b] for b in SPECIAL[k]] + right, E - {(1, y) for y in Y}, Y


# ------------------------------------------------------------------ complete graph without one edge
def near(n):
    """blocks of N'_n (n>=10) resp. of the systems of s:nearshort (4<=n<=9)"""
    E = {(a, b) for b in range(n + 1) for a in range(b)} - {(0, n)}
    if n >= 10:
        F = A1.fam_N(n); bl = F.factors()
        want = [W(x) for s in ("71604325 807162543 9081536274", "71526043 807162345 9081635274") for x in s.split()]
        prose(r"\txt{71604325 807162543 9081536274}", r"\txt{71526043 807162345 9081635274}")
        for b in bl:
            if set(b[0]) == {(7, -1), (8, -1), (9, -1)}:
                b[:] = [o for o in b if o[9, -1][-1] == 4]
                assert [o[s, -1] for o in b for s in (7, 8, 9)] == want
        return bl, E
    if n <= 5:
        key = (n, "123" if n == 4 else "1234")
        return [tup(b) for b in (A2.OUTER, A2.refl(A2.OUTER, n), A2.INNER[key][0])], E
    return [tup(b) for b in A2.C[n]] + [tup(A2.refl(b, n)) for b in A2.C[n]], E


def cuts(n):
    """the sequence of (j, z_j)"""
    if n >= 10:
        z = lambda j: j - 1 if j >= 12 else {11: 10, 10: 5, 9: 4}[j]
        return [(j, z(j)) for j in range(n - 1, 8, -1) if j <= 11 or j % 4 in (0, 1)]
    return [(4, 3)] if n >= 6 else []


# ------------------------------------------------------------------ the three operations
def op_leaf(S, l, v):
    """double:leaf; returns None if the arm at v^- is not trivial"""
    if S[v, -1] != (v,): return None
    js = [p for p, w in S.items() if l in w and p[0] != l]
    assert len(js) == 1 and js[0][1] == -1 and S[js[0]][-2:] == (v, l), S
    U = {p: w for p, w in S.items() if p[0] not in (l, v)}
    U[js[0]] = S[js[0]][:-1]; U[F1] = S[l, 1][1:]; U[F2] = S[v, 1]
    return U


def op_two(S, y, x, c):
    """double:two; returns (U, U')"""
    R = S[y, 1]; i = R.index(x); P, Q = R[1:i], R[i + 1:]
    (b,) = [p for p, w in S.items() if w[-1] == y and p != (y, -1)]
    U = dict(S)
    U[F1] = (c,) + S[x, -1]; U[F2] = (c, x) + P[::-1] + (y,); U[y, 1] = (y, x) + Q; U[x, -1] = (x, y, c)
    V = dict(U)
    U[y, -1] = (y, c); V[y, -1] = (y,); V[b] = S[b] + (c,)
    return U, V


def op_cut(U, a, b, z, v):
    """double:cut, with the hypotheses (i)-(iii) asserted"""
    P = U[a]; assert P[-1] == v and v not in U[b] and z in U[b] and a != b
    k = U[b].index(z); zQ = U[b][k:]
    assert not set(zQ) & set(P) and all(w < a[0] for w in zQ)
    N = dict(U); N[a] = P + zQ; N[b] = U[b][:k + 1] + (v,)
    return N


# ------------------------------------------------------------------ matchings
def match(S):
    by = {}
    for p, w in S.items(): by.setdefault(w[-1], []).append(p)
    A = {}
    for a, b in by.values(): A[a], A[b] = b, a
    return A


def comp_ids(A, M):
    cid, c = {}, 0
    for p in A:
        if p in cid: continue
        q = p
        while q not in cid:
            cid[q] = c; q = A[q]; cid[q] = c; q = M[q]
        c += 1
    return cid, c


def closes(A, M): return comp_ids(A, M)[1] == 1


def unit_errors(v, verts, E, U):
    """violations of the definition of a two-fold unit system on v, verts (v smallest)"""
    e = []
    if set(U) != {(w, s) for w in verts for s in (-1, 1)} | {F1, F2}: e.append("ports")
    for p, w in U.items():
        o = v if p[0] == "F" else p[0]
        if w[0] != o or len(set(w)) != len(w): e.append(("path", p, w))
        if p[0] == "F" and len(w) < 2: e.append(("trivial", p))
        if p[0] != "F" and any((x - o) * p[1] <= 0 for x in w[1:]): e.append(("sign", p, w))
    if inv(U.values()) != Counter({x: 2 for x in E}): e.append("edges")
    if Counter(w[-1] for w in U.values()) != Counter({x: 2 for x in [v] + list(verts)}): e.append("ends")
    return e


def solve(blocks, M, rnd=random):
    """a member of the product of the blocks that closes M: descent by exchanges within blocks"""
    ch = [rnd.randrange(len(b)) for b in blocks]
    S = {}
    for b, i in zip(blocks, ch): S.update(b[i])
    cur = comp_ids(match(S), M)[1]
    while cur > 1:
        for k in rnd.sample(range(len(blocks)), len(blocks)):
            hit = False
            for i in range(len(blocks[k])):
                T = {**S, **blocks[k][i]}
                c = comp_ids(match(T), M)[1]
                if c < cur: S, cur, hit = T, c, True; break
            if hit: break
        else:
            return None
    return S


def rand_matching(ports, rnd=random):
    p = list(ports); rnd.shuffle(p); M = {}
    for a, b in zip(p[::2], p[1::2]): M[a], M[b] = b, a
    return M


def kind(m, d):
    """row of the table double:coverage"""
    if m in (4, 5): return "direct" if d <= m - 2 else "leaf"
    if m in (6, 7): return "two" if d == 2 else "leaf"
    if m <= 11: return "two" if d <= 3 else "leaf"
    return "two" if d <= m - 9 - 2 * gg(m) else "leaf"


DIRECT = {}
for (m, d), lab in {(4, 2): "double:t-42", (5, 2): "double:t-52", (5, 3): "double:t-53"}.items():
    DIRECT[m, d] = []
    for r in table(lab):
        ws = [W(x) for x in txt(r[1])[0].split()]
        ports = [F1, F2] + [(v, s) for v in range(2, m + 1) for s in (-1, 1)]
        assert len(ws) == len(ports)
        DIRECT[m, d].append((dict(zip(ports, ws)), txt(r[0])[0], re.findall(r"\d\d", r[2])))
