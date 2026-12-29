"""Data of parts/A2_short.tex.  Every table is parsed from the saved .tex file.  Words that occur only
in running text are typed here once, and `prose` asserts that they occur in the .tex file.
Boundaries of A1_large.tex are read from the saved A1_large.tex.  Words are strings (A=10, B=11)."""
import re, sys
from collections import Counter
from itertools import product, permutations
from pathlib import Path
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
PARTS = HERE.parent.parent / "parts"
TEX = (PARTS / "A2_short.tex").read_text()
FLAT = " ".join(TEX.split())
A1 = (PARTS / "A1_large.tex").read_text()
LET = "0123456789AB"
VAL = {c: i for i, c in enumerate(LET)}


def rows_after(text, tag, count=1):
    t = text.split(tag, 1)[1]
    out = []
    for _ in range(count):
        t = t.split(r"\begin{tabular}", 1)[1]
        body, t = t.split(r"\end{tabular}", 1)
        body = body.split(r"\midrule", 1)[1].split(r"\bottomrule")[0]
        body = body.replace(r"\midrule", "").replace(r"\addlinespace", "")
        out += [[" ".join(c.split()) for c in r.split("&")] for r in body.split(r"\\") if r.strip()]
    return out


def table(label): return rows_after(TEX, r"\tabletitle{%s}" % label)
def txt(cell): return re.findall(r"\\txt\{([^}]*)\}", cell)
def num(cell): return re.sub(r"[^0-9]", "", cell)


def prose(*frags):
    for f in frags:
        assert " ".join(f.split()) in FLAT, "not in the tex: " + f


def pair(a, b): return tuple(sorted((VAL[a], VAL[b])))


def inv(words):
    return Counter(pair(a, b) for w in words for a, b in zip(w, w[1:]))


def refl_word(w, m): return "".join(LET[m - VAL[c]] for c in w)


def refl(block, m):
    return [{(m - v, -s): refl_word(w, m) for (v, s), w in o.items()} for o in block]


def neg(options): return [{(VAL[w[0]], -1): w for w in o.split()} for o in options]
def pos(options): return [{(VAL[w[0]], +1): w for w in o.split()} for o in options]


def parse_inv(s):
    c = Counter()
    for i, row in enumerate(s.split("/")):
        if row != "-":
            for x in row:
                c[i, VAL[x]] += 1
    return c


def parse_sum(s):
    """'01+2(03+12)-13' -> Counter"""
    c, i, s = Counter(), 0, s.replace(" ", "")
    for sign, k, body, single in re.findall(r"([+-]?)(?:(\d)\(([\d+]+)\)|(\d\d))", s):
        f = (-1 if sign == "-" else 1) * (int(k) if k else 1)
        for p in (body.split("+") if body else [single]):
            c[pair(*p)] += f
    return c


OUTER = [{(0, -1): "0", (1, -1): "1", (2, -1): "210"}, {(0, -1): "0", (1, -1): "10", (2, -1): "21"}]


def base(size):
    seg = [r for r in rows_after(A1, r"\tabletitle{lcl:base}")]
    cur, res = None, {10: [], 12: []}
    for r in seg:
        if "mathcal" in r[0]:
            cur = 10 if "10" in r[0] else 12
        if r[1]:
            res[cur].append([])
        res[cur][-1] += txt(r[2])
    return [neg(g) for g in res[size]]


def variant(label, count, key):
    """groups of a block of lcl:ten / lcl:twelve; key = (first cell, second cell)"""
    on, res = False, [[], [], []]
    for r in rows_after(A1, r"\tabletitle{%s}" % label, count):
        if r[1]:
            on = (r[0], r[1]) == key
        if on:
            for k in range(3):
                res[k] += txt(r[2 + k])
    assert res[0]
    return [neg(g) for g in res]


B10, B12 = base(10), base(12)

# groups 1..85
GROUPS = {}
for lab in ("g2", "g2b", "g3", "g3b", "g3c", "g4"):
    for r in table("A2:tab-" + lab):
        cells = [r[:3], r[3:]] if lab == "g2" else [r]
        for c in cells:
            if c and c[0]:
                last = int(c[0]); GROUPS[last] = []
            for x in c[1:]:
                GROUPS[last] += neg(txt(x))
GROUPINV = {}
for lab in "1234":
    for r in table("A2:tab-i" + lab):
        for k in range(0, len(r), 2):
            if r[k]:
                GROUPINV[int(r[k])] = parse_inv(txt(r[k + 1])[0])

# sides as lists of blocks
SIDES = {}
for lab in ("fp", "d", "q"):
    for r in table("A2:tab-" + lab):
        for k in range(0, len(r), 2):
            if not r[k]:
                continue
            kind, m, arg = re.match(r"\$\\mathcal ([FPDQ])_\{(\d+)\}(?:\((.*)\))?\$$", r[k]).groups()
            SIDES[kind, int(m), arg or ""] = [OUTER] + [GROUPS[int(g)] for g in r[k + 1].strip("$").split(",")]
SIDES["F", 11, ""] = [OUTER] + B12
near = {}
for r in table("A2:tab-near"):
    if r[0]:
        m = int(r[0]); near[m] = ([], [])
    near[m][0].append(txt(r[2])[0]); near[m][1].append(txt(r[3])[0])
NEARTARGETS = {m: near[m][1] for m in near}
C = {m: [OUTER, B10[0]] + ([B10[1]] if m > 7 else []) + [neg(near[m][0])] for m in near}
prose(r"\txt{A1928370546}")
C[10] = [OUTER] + B10 + [neg(["A1928370546"])]
right = {}
for r in table("A2:tab-right"):
    if r[0]:
        m = int(r[0]); right[m] = [int(re.findall(r"L_(?:\{)?(\d+)", r[1])[-1]), txt(r[3]), []]
    right[m][2] += [t for t in txt(r[4])]
FPLUS = {}
for m, (last, r2, opts) in right.items():
    part = [OUTER] + B10[:{4: 1, 6: 2, 9: 3}[last]]
    FPLUS[m] = [refl(b, m) for b in part] + ([pos(r2)] if r2 else []) + [pos(opts)]


def small(label, sts):
    """rows of an inner table; returns (block, targets, exchanges)"""
    b, t, e = [], [], []
    for r in table(label):
        ws = txt(r[1])[0].split()
        b.append({(int(s[1]), -1 if s[0] == "L" else 1): w for s, w in zip(sts.split(), ws)})
        assert len(ws) == len(sts.split())
        t.append(txt(r[0])[0]); e.append(re.findall(r"\d\d", r[2]) if len(r) > 2 else None)
    return b, t, e


INNER = {(4, "123"): small("A2:tab-n4", "L3 L4 R1 R0"), (5, "1234"): small("A2:tab-n5", "L3 L4 L5 R2 R1 R0"),
         (4, "1"): small("A2:tab-41", "L3 R1 R0 L4"), (5, "12"): small("A2:tab-52", "L3 R2 L4 R1 L5 R0"),
         (5, "123"): small("A2:tab-53", "R2 L3 L4 R1 L5 R0")}
for lab, head in (("n4", "$L_3,L_4,R_1,R_0$"), ("n5", "$L_3,L_4,L_5,R_2,R_1,R_0$"), ("41", "$L_3,R_1,R_0,L_4$"),
                  ("52", "$L_3,R_2,L_4,R_1,L_5,R_0$"), ("53", "$R_2,L_3,L_4,R_1,L_5,R_0$")):
    assert head in TEX.split(r"\tabletitle{A2:tab-%s}" % lab)[1].split(r"\midrule")[0]


def halving42():
    """the sixteen systems for m=4, N={1,3} with their ordered pairs"""
    out = []
    sts = [(v, s) for v in range(5) for s in (-1, 1)]
    for sw in (0, 1):
        for r in table("A2:tab-42"):
            ps, ws = txt(r[0])[0].split(), txt(r[1])[0].split()
            if sw:
                assert ws[2] == "10" and ws[4] == "21"
                ws[2], ws[4] = "1", "210"
                ps = [p.translate(str.maketrans("24", "42")) for p in ps]
            out.append((dict(zip(sts, ws)), [frozenset(sts[int(c)] for c in p) for p in ps]))
    return out


def five_one():
    rs = rows_after(TEX, r"\case{$m=5$, $d=1$}")
    T = []
    for r in rs:
        a, b = txt(r[1])
        l5 = txt(r[0])[0]
        for x, y in ((a, b), (b, a)):
            T.append({(5, -1): l5, (1, 1): x, (0, 1): "0" + y})
        assert l5[-1] == num(r[2]) and a[-1] + b[-1] == num(r[3])
    prose("$R_2=253$", "$(31,412)$ and $(312,41)$")
    return [OUTER, refl(OUTER, 5), pos(["253"]), neg(["31 412", "312 41"]), T]


def product_block(blocks):
    out = []
    for c in product(*blocks):
        d = {}
        for o in c:
            assert not (set(d) & set(o)); d.update(o)
        out.append(d)
    return out


# ---- m=6, d=2,3: families by case
rA = rows_after(TEX, r"\case{The case $\{1^-,2^-\}\in M$}")
rB = rows_after(TEX, r"\case{The case $\{1^-,2^-\}\notin M$}")


def sixlow(d):
    r = rA[d - 2]
    assert r[0] == str(d)
    col = {}
    for t, cell in zip("023", r[2:]):
        for w in txt(cell)[0].split():
            col[w[0], t] = w
    A = []
    for f in permutations("023"):
        if f[0] == "0":
            continue
        ws = ["0", "1", "2", txt(r[1])[0]] + [col[x, t] for x, t in zip("456", f)]
        assert "".join(w[-1] for w in ws[4:]) == "".join(f)
        A += neg([" ".join(ws)])
    B = []
    for q in rB:
        w = txt(q[d - 1])[0]
        assert "".join(x[-1] for x in w.split()) == txt(q[3])[0]
        B += neg(["0 1 21 " + w])
    return A, B[:2], B[2:]


def sevenlow(d):
    prose("$(2,321)$ or $(21,32)$ for $d=2$, and $(2,3201)$ or $(201,32)$ for $d=3$",
          "$i103$ for $d=2$ and with $i1203$ for $d=3$, the arm $L_k$ begins with $k142$",
          "$41230$ and $k142$, or $412$ and $k14230$", "$L_7=7261534$", "$L_7=726153$",
          "$i1034$ or $i12034$")
    out = []
    for l23 in ((("2", "321"), ("21", "32")) if d == 2 else (("2", "3201"), ("201", "32"))):
        for i, k in ("56", "65"):
            for l4, lk in (("41230", k + "142"), ("412", k + "14230")):
                for ext in (0, 1):
                    li = i + ("103" if d == 2 else "1203") + ("4" if ext else "")
                    out += neg([" ".join(["0", "1", *l23, l4, li, lk, "726153" if ext else "7261534"])])
    return out


def sixtwo():
    """three cases, before reflection"""
    prose("(L_5,L_6)=(503142,6152043)\\quad\\text{or}\\quad(514203,6134052)",
          "(2,3201,4031),\\qquad(201,32,4031),\\qquad(201,31,4032)",
          "L_1=1,\\qquad L_2=20,\\qquad L_3=301,\\qquad L_4=40132", "(1,201,3102,4130)",
          "(L_5,L_6)=(52403,6150432)\\quad\\text{or}\\quad(50432,6152403)", "Let $L_1=10$, and choose")
    hi = ["503142 6152043", "514203 6134052"]
    c1 = neg(["0 10 %s %s" % (a, b) for a in ("2 3201 4031", "201 32 4031", "201 31 4032") for b in hi])
    c2 = neg(["0 1 20 301 40132 " + b for b in hi])
    c3 = neg(["0 1 201 3102 4130 " + b for b in ("52403 6150432", "50432 6152403")])
    return c1, c2, c3


def seventhree():
    out = []
    for r in table("A2:tab-three"):
        assert "".join(w[-1] for w in txt(r[2])[0].split()) == txt(r[3])[0]
        for a in txt(r[1]):
            out += neg([a + " " + txt(r[2])[0]])
    assert len(out) == 8
    return [OUTER, out]


def deletion_rows():
    res = []
    for r in table("A2:tab-del"):
        z = lambda c: [] if c == "---" else re.findall(r"\d\d", c)
        res.append((int(r[0]), int(r[1]), "" if r[2] == "---" else num(r[2]), num(r[3]), z(r[4]), z(r[5]), z(r[6])))
    return res


if __name__ == "__main__":
    print(len(GROUPS), "groups,", len(GROUPINV), "inventories,", len(SIDES), "left sides")
