"""Follows the proof of Proposition A1:partial: for all (m,d,e) in its range it builds the graph and the family from the
tables of the text and verifies it.  Also checks Lemma lcl:small.   python3 check_selection.py [MAX_M] (default 44)"""
import sys
from itertools import permutations
from families import *
from check_families import verify, exchange_connected
import eppdc_check as ec
MAX = int(sys.argv[1]) if len(sys.argv) > 1 else 44


def prs(cell): return re.findall(r"(?<![0-9A])[0-9A]{2}(?![0-9A])", cell)
def lowcell(c): return sorted(DIG[x] for x in (txt(c)[0] if txt(c) else c.strip("$")))
def P(p): return tuple(DIG[c] for c in p)


def small_family(m, d):
    """factors of Lemma lcl:small applied to L_m"""
    base = fam_L(m).factors()
    keep = [F for F in base if not any((i, -1) in F[0] for i in range(1, 7))]
    F1 = [{(1, -1): (1,), (2, -1): a, (3, -1): b} for a, b in
          ([((2,), (3, 2, 1)), ((2, 1), (3, 2))] if d == 2 else [((2,), (3, 2, 0, 1)), ((2, 0, 1), (3, 2))])]
    F2 = []
    for x3, x2, x0 in permutations((4, 5, 6)):
        for ins in (x2, x0):
            if ins == 4: continue
            w3 = (x3, 1, 0, 3) if d == 2 else (x3, 1, 2, 0, 3)
            w2 = (x2, 1, 4, 2) if ins == x2 else (x2, 1, 2)
            w0 = (x0, 1, 4, 2, 3, 0) if ins == x0 else (x0, 1, 2, 3, 0)
            F2.append({(x3, -1): w3, (x2, -1): w2, (x0, -1): w0})
    class Fam: pass
    f = Fam(); f.m = m; f.factors = lambda: keep + [F1, F2]
    E = edges_L(m) - {(1, 3)} | {(0, 3)} | ({(0, 2)} if d == 3 else set())
    return f, E


def degree_info(E, m, comp_edges=None):
    N = {b for a, b in E if a == 0}
    miss = {(a, b) for b in range(1, m + 1) for a in range(1, b)} - set(E)
    ends = [x for e in miss for x in e]
    assert len(set(ends)) == len(ends) and set(ends) <= N and N != set(range(1, m + 1))
    return len(N), len(miss)


done = defaultdict(set)
calls = 0
def record(m, fam, E):
    global calls
    calls += 1
    verify(fam, E, 1 if calls % 25 == 0 else 0)
    done[m].add(degree_info(E, m))


def deletions(kind, m, base, left, tails_, right):
    """all numbers e of deletions by the recipe of the proof; left/right lists of pairs, tails_ list of centres"""
    sets = ([("L", left)] if left else []) + ([("R", right)] if right else []) + [("Q", k) for k in tails_]
    ones = [s for s in sets if s[0] == "Q" or len(s[1]) == 1]; twos = [s for s in sets if s not in ones]
    a, b = len(ones), len(twos); assert a >= 1
    for e in range(a + 2 * b + 1):
        y = min(b, e // 2); x = e - 2 * y; assert 0 <= x <= a
        ch = twos[:y] + ones[:x]
        kw = dict(base, J=next((tuple(s[1]) for s in ch if s[0] == "L"), ()), Jr=next((tuple(s[1]) for s in ch if s[0] == "R"), ()),
                  Q=[s[1] for s in ch if s[0] == "Q"])
        yield kw
    # all sets at once as well
    yield dict(base, J=tuple(left), Jr=tuple(right), Q=list(tails_))


low = [(int(r[0]), lowcell(r[1]), prs(r[2]), prs(r[3])) for r in tabulars("A1:lowdegree")]
ten = [(int(r[0]), int(r[1]), lowcell(r[2]), prs(r[3]), prs(r[4])) for r in tabulars("A1:firstten")]
last = [(int(r[0]), "" if r[1] == "---" else re.sub(r"[$, ]", "", r[1]), lowcell(r[2]), prs(r[3]), prs(r[4])) for r in tabulars("A1:lastten")]
SYM = dict(p=["13"], q=["24"], b=["13", "24"], c=["13", "25"])
middle = {int(r[0]): r[1:] for r in tabulars("A1:middle")}

if __name__ == "__main__":
    for m in range(12, MAX + 1):
        g = (m - 11) // 4
        record(m, fam_L(m), edges_L(m))
        record(m, fam_L(m, extra=True), edges_L(m, extra=True))
        record(m, fam_L(m, "67"), edges_L(m, "67"))
        for d in (2, 3):
            f, E = small_family(m, d); record(m, f, E)
        for n, N, left, other in low:
            Z = "".join(map(str, N[1:])); assert N[0] == 1 and len(N) == n
            for t in range(g + 1):
                gr = complete_groups(m)[g - t:]            # the last t groups, so that the boundary case occurs
                tl, right = [], []
                for p in other:
                    k = P(p)[0] + 1
                    if k <= m - 5: tl.append(k)
                    else: assert m == 12 and p == "79"; right.append("35")
                for H in gr:
                    if H <= m - 5: tl.append(H)
                    else: right.append({3: "24", 4: "35"}[m - H])
                assert len(right) <= 1
                assert len(left) + len(tl) + len(right) == (n + 2 * t) // 2
                for kw in deletions("L", m, dict(Z=Z, groups=gr), left, tl, right):
                    record(m, fam_L(m, **kw), edges_L(m, **kw))
    for m in range(15, MAX + 1):
        g = (m - 11) // 4; q = m - 4 * g - 7; assert 4 <= q <= 7
        G = complete_groups(m)
        for n, s, N, left, tp in ten:
            assert N == sorted(set(range(1, 11)) - set(DLIST[:s])) and len(N) == n
            for qq, om, NN, right, tq in last:
                if qq != q: continue
                assert {q, q - 1, q - 2} - {q - "STU".index(c) for c in om} | set(range(1, q - 2)) == set(NN)
                if len(NN) % 2 and not (s == 0): continue
                for full in range(g):                       # number of earlier groups with all edges kept
                    if len(NN) % 2 and full < g - 1: continue
                    lost = {H: ("" if i < full else "SU") for i, H in enumerate(G[:-1])}; lost[G[-1]] = om
                    tl = [P(p)[0] + 1 for p in tp] + [m - 5 for p in tq]
                    assert all(p == "46" for p in tq)
                    for H in G[:-1]: tl += [H + 1] + ([H] if lost[H] == "" else [])
                    assert max(tl) <= m - 5
                    d = n + len(NN) + sum(4 if lost[H] == "" else 2 for H in G[:-1])
                    assert len(left) + len(right) + len(tl) == d // 2
                    kws = deletions("N", m, dict(s=s, lost=lost), left, tl, right)
                    for kw in kws: record(m, fam_N(m, **kw), edges_N(m, **kw))
    for m, cells in middle.items():
        for s, c in enumerate(cells):
            if c == "---": assert m - 1 - s < 8 and m >= 12; continue
            left = ["13", "25"] if s == 0 else ["13"] if s == 1 else ["15"]
            tl = [P(p)[0] + 1 for p in prs(c.split(r"\st")[0])]; right = SYM[re.search(r"\\st (\w)", c)[1]]
            assert all(5 <= k <= m - 5 for k in tl) and len(left) + len(tl) + len(right) == (m - 1 - s) // 2
            for kw in deletions("N", m, dict(s=s), left, tl, right): record(m, fam_N(m, **kw), edges_N(m, **kw))
    for m in range(10, MAX + 1):
        lo = {10: 4, 11: 5}.get(m, 1)
        want = {(d, e) for d in range(lo, m) for e in range(d // 2 + 1)}
        assert want <= done[m], (m, sorted(want - done[m]))
    # the explicit list for 10 <= m <= 14 in the text
    t = TEX.split("neighbour of $0$ that is not covered if $d$ is odd")[1].split(r"\midrule")[1].split(r"\bottomrule")[0].replace(r"\addlinespace", "")
    cur, n = None, 0
    for r in t.split(r"\\"):
        if not r.strip(): continue
        c = [x.strip() for x in r.split("&")]
        cur = int(c[0]) if c[0] else cur; s = int(c[1])
        ps = [tuple(map(int, p)) for p in re.findall(r"\\langle(\d+),(\d+)\\rangle", r)] + [tuple(map(int, p)) for x in c[2:5] for p in re.findall(r"(?<![\d,])(\d)(\d)(?!\d)", re.sub(r"\\langle.*?\\rangle", " ", x.replace(",", " ")))]
        cov = [x for p in ps for x in p]; N = set(range(1, cur)) - set(DLIST[:s])
        assert len(cov) == len(set(cov)) and set(cov) <= N and len(ps) == len(N) // 2, r
        assert (N - set(cov)) == ({int(c[5].strip("$"))} if c[5] != "---" else set()), r; n += 1
    print("selection ok: every (d,e) in the range of A1:partial for 10 <= m <= %d; %d families; %d rows of the explicit list" % (MAX, calls, n))
