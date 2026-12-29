"""Generator of the systems of parts/A1_large.tex.  Every table is read from the saved .tex file;
the rays and the heads lambda_i are typed once here exactly as in the displays (A1:ray), (A1:tenlast),
(A1:heads).  Words are tuples of vertices."""
import re, sys
from collections import Counter, defaultdict
from itertools import product
from pathlib import Path
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
TEX = (HERE.parent.parent / "parts" / "A1_large.tex").read_text()


def tabulars(label, count=1):
    """rows (lists of cells) of the first `count` tabulars after \\tabletitle{label}; '--' marks a midrule"""
    t = TEX.split(r"\tabletitle{%s}" % label)[1]
    out = []
    for _ in range(count):
        t = t.split(r"\begin{tabular}", 1)[1]
        body, t = t.split(r"\end{tabular}", 1)
        body = body.split(r"\midrule", 1)[1].split(r"\bottomrule")[0].replace(r"\addlinespace", "")
        for part_no, part in enumerate(body.split(r"\midrule")):
            if part_no:
                out.append("--")
            for row in part.split(r"\\"):
                if row.strip():
                    out.append([" ".join(c.split()) for c in row.split("&")])
    return out


def txt(cell):
    return re.findall(r"\\txt\{([^}]*)\}", cell)


DIG = {c: i for i, c in enumerate("0123456789AB")}


def words(s):
    return [tuple(DIG[c] for c in w) for w in s.split()]


def pair(s):
    a, b = (DIG[c] for c in s)
    return (min(a, b), max(a, b))


def inv(ws):
    c = Counter()
    for w in ws:
        for a, b in zip(w, w[1:]):
            c[min(a, b), max(a, b)] += 1
    return c


def add(*cs, sign=None):
    r = Counter()
    for i, c in enumerate(cs):
        for k, v in c.items():
            r[k] += v * (sign[i] if sign else 1)
    return {k: v for k, v in r.items() if v}


# ------------------------------------------------------------------ boundaries: list of groups
COMMON = [[[(0,)]], [words("1 210"), words("10 21")]]


def load_base():
    res, cur = {}, None
    for row in tabulars("lcl:base"):
        if row == "--":
            continue
        if "mathcal" in row[0]:
            cur = 10 if "10" in row[0] else 12
            res[cur] = list(COMMON)
        if row[1]:
            res[cur].append([])
        res[cur][-1] += [words(t) for t in txt(row[2])]
    return res


BASE = load_base()


def load_var(label, count, size):
    keep = BASE[size][:2] if size == 10 else BASE[size][:3]
    res = {}
    for row in tabulars(label, count):
        if row[1]:
            z = "" if row[0] == "---" else row[0]
            J = tuple(re.findall(r"[0-9AB]{2}", row[1]))
            key = (int(z) if size == 10 else z, J)
            res[key] = keep + [[], [], []]
        for c in range(3):
            res[key][-3 + c] += [words(t) for t in txt(row[2 + c])]
    res[(0 if size == 10 else "", ())] = BASE[size]
    return res


B10 = load_var("lcl:ten", 3, 10)
B12 = load_var("lcl:twelve", 2, 12)
DLIST = [2, 3, 4, 6, 8]


# ------------------------------------------------------------------ rays and heads
def disp(h):
    d = [0, -3, 2, -2]
    for j in range(2, h + 1):
        d += [2 * j, -2 * j - 1, 2 * j - 1, -2 * j]
    return d


def ray_a(k, h): return tuple(k + x for x in disp(h))
def ray_b(k, h): return tuple(k - x for x in disp(h))


def letters(H):
    d = {c: H - 4 + i for i, c in enumerate("PQRSTUVW")}
    d["X"] = H - 5
    return d


def named(s, d):
    return tuple(int(c) if c.isdigit() else d[c] for c in s)


def lam(i):
    if i == 10: return (10, 1, 8, 2, 9, 3, 7, 0, 5)
    if i == 11: return (11, 1, 9, 0, 10, 2, 7, 3, 8, 5)
    H = i // 4 * 4
    d = letters(H)
    k = i // 2
    if i == H:     p, r, h = "T0S1Q2R", ray_a, (k - 4) // 2
    if i == H + 1: p, r, h = "U0T1R3S2", ray_b, (k - 4) // 2
    if i == H + 2: p, r, h = "V1T2U3R0S", ray_a, (k - 5) // 2
    if i == H + 3: p, r, h = "W1U0V2", ray_b, (k - 3) // 2
    return named(p, d) + r(k, h)[::-1]


def repl(word, old, new):
    assert word[:len(old)] == old, ("old prefix", old, word)
    assert old[0] == new[0] and old[-1] == new[-1]
    return new + word[len(old):]


def central(m):
    return {c: m - i for i, c in enumerate("MABCDEF")}


def lam_star(m):
    for row in tabulars("A1:phi"):
        if int(row[0]) == m % 4 and txt(row[1]):
            d = central(m)
            return repl(lam(m), named(txt(row[1])[0], d), named(txt(row[2])[0], d))
    return lam(m)


LEAF = {r[0].strip("$"): r for r in tabulars("lcl:leaf") if r != "--"}


def mu(i):
    H = i // 4 * 4
    row = LEAF["TUVW"[i - H]]
    c = 1 if H == 12 else 3
    d = letters(H)
    return repl(lam(i), named(txt(row[c])[0], d), named(txt(row[c + 1])[0], d))


def reflect(w, m): return tuple(m - x for x in w)


def row_r(m): return m % 4 if m >= 15 else m


def positive_rows(m):
    cur, out = None, []
    for row in tabulars("A1:positive"):
        if row == "--": continue
        if row[0]: cur = int(row[0])
        if cur == row_r(m):
            out.append((int(row[1][1]), txt(row[2])[0], txt(row[3])[0]))
    return out


def rho(m):
    d = central(m)
    res = {j: reflect(lam(m - j), m) for j in range(m - 9)}
    for j, old, new in positive_rows(m):
        res[j] = repl(res[j], named(old, d), named(new, d))
    return res


# ------------------------------------------------------------------ complete groups
def complete_groups(m): return list(range(12, m - 2, 4))


NG = {}
for r in tabulars("A1:Ngroup"):
    NG["" if r[0] == "---" else re.sub(r"[$, ]", "", r[0])] = [txt(c)[0] for c in r[1:]]
LG = {}
_c = None
for r in tabulars("A1:Lgroup"):
    if r[0]: _c = "12" if r[0] == "$12$" else "16"
    LG[_c, "" if r[1] == "---" else "SU"] = [txt(c)[0] for c in r[2:]]


# ------------------------------------------------------------------ assembled families
class Family:
    """left: groups of the left boundary; right: groups of the right boundary before reflection;
    heads: dict start -> head;  Q: centres with short tails."""
    def __init__(self, m, ell, left, right, heads, Q=()):
        self.m, self.ell, self.left, self.right, self.heads, self.Q = m, ell, left, right, heads, set(Q)
        cen = defaultdict(list)
        for s, w in heads.items(): cen[w[-1]].append(s)
        self.cen = dict(cen)
        assert sorted(cen) == list(range(ell, m - 4)) and all(len(v) == 2 for v in cen.values()), (m, cen)

    def factors(self):
        """list of factors; a factor is a list of alternatives; an alternative is a dict start -> word"""
        F = []
        for g in self.left: F.append([{(w[0], -1): w for w in alt} for alt in g])
        for g in self.right: F.append([{(self.m - w[0], 1): reflect(w, self.m) for w in alt} for alt in g])
        for k, (p, q) in sorted(self.cen.items()):
            t1, t2 = (k - 1, k + 1), (k + 1, k - 1)
            if k in self.Q: t1, t2 = t1[:1], t2[:1]
            F.append([{p: self.heads[p] + t1, q: self.heads[q] + t2},
                      {p: self.heads[p] + t2, q: self.heads[q] + t1}])
        return F


def heads_N(m, lost=None, star=True):
    lost = lost or {}
    lamb = {i: lam(i) for i in range(10, m + 1)}
    if star: lamb[m] = lam_star(m)
    heads = {(i, -1): w for i, w in lamb.items()}
    heads.update({(m - i, 1): reflect(w, m) for i, w in lamb.items()})
    for H, c in lost.items():
        d = letters(H)
        for x in range(4):
            heads[H + x, -1] = repl(heads[H + x, -1], named(NG[""][x], d), named(NG[c][x], d))
    return heads


def fam_N(m, s=0, J=(), Jr=(), lost=None, Q=()):
    return Family(m, 5, B10[s, tuple(J)], B10[0, tuple(Jr)], heads_N(m, lost), Q)


def fam_L(m, Z="", J=(), Jr=(), groups=(), Q=(), extra=False):
    heads = {(i, -1): mu(i) for i in range(12, m + 1)}
    heads.update({(j, 1): w for j, w in rho(m).items()})
    for H in groups:
        d = letters(H); c = "12" if H == 12 else "16"
        for x in range(4):
            heads[H + x, -1] = repl(heads[H + x, -1], named(LG[c, ""][x], d), named(LG[c, "SU"][x], d))
    if extra:
        d = central(m); cur = None
        if m % 2 == 0 and m >= 16:
            for row in tabulars("A1:one"):
                if row[0]: cur = int(row[0])
                if cur == m % 4:
                    st = (m, -1) if row[1] == "$m^-$" else (int(row[1][1]), 1)
                    heads[st] = repl(heads[st], named(txt(row[2])[0], d), named(txt(row[3])[0], d))
        w = heads[m, -1]
        a, b = sorted((w.index(1), w.index(m - 1)))
        assert b == a + 1 and 0 not in w
        heads[m, -1] = w[:b] + (0,) + w[b:]
        w = heads[0, 1]
        assert w[:2] == (0, 1) and m - 1 not in w
        heads[0, 1] = (0, m - 1) + w[1:]
    return Family(m, 6, B12[Z, tuple(J)], B10[0, tuple(Jr)], heads, Q)


def edges_N(m, s=0, J=(), Jr=(), lost=None, Q=()):
    E = {(a, b) for b in range(m + 1) for a in range(b)}
    rm = [(0, m)] + [(0, x) for x in DLIST[:s]] + [pair(j) for j in J]
    rm += [tuple(sorted(m - x for x in pair(j))) for j in Jr] + [(k - 1, k + 1) for k in Q]
    for H, c in (lost or {}).items(): rm += [(0, letters(H)[x]) for x in c]
    assert len(set(rm)) == len(rm) and set(rm) <= E, (m, rm)
    return E - set(rm)


def edges_L(m, Z="", J=(), Jr=(), groups=(), Q=(), extra=False):
    E = {(a, b) for b in range(1, m + 1) for a in range(1, b)} | {(0, 1)}
    ad = [(0, int(z)) for z in Z] + [(0, H + e) for H in groups for e in (-1, 1)] + ([(0, m - 1)] if extra else [])
    rm = [pair(j) for j in J] + [tuple(sorted(m - x for x in pair(j))) for j in Jr] + [(k - 1, k + 1) for k in Q]
    assert len(set(rm)) == len(rm) and set(rm) <= E and not set(ad) & E
    return (E | set(ad)) - set(rm)
