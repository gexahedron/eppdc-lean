"""(3)+(4): enumerate the instances (m,d,e) of prop:dense (i),(ii) for the clique sizes of this section, build the
systems of the statement named in the coverage table, verify that they are systems on the right graph, and test
the family of these systems against the exterior matchings: all of them for m<=8, RANDOM ones for m>=9.
For the constructions that depend on M (A2:sixlow, A2:sixtwo) the family prescribed for M is used."""
import subprocess, time
from model import *
from eppdc_check import system_errors, terminal_matching, all_matchings, closes
RANDOM = 1000000
T0 = time.time()


def family(blocks, cap=6000):
    """all systems of a product (or a random subset of `cap` of them), as dicts start -> tuple"""
    n = 1
    for b in blocks: n *= len(b)
    if n <= cap:
        return product_block(blocks), n
    import random
    random.seed(1); out = []
    for _ in range(cap):
        d = {}
        for b in blocks: d.update(random.choice(b))
        out.append(d)
    return out, n


def tup(o): return {k: tuple(VAL[c] for c in w) for k, w in o.items()}


def graph_of(sysm):
    return {frozenset((a, b)) for w in sysm.values() for a, b in zip(w, w[1:])}


def check_graph(m, d, e, E):
    """E: is it (up to the choice of names) the graph with d neighbours of 0 and e deleted disjoint edges?"""
    N = {x for x in range(1, m + 1) if frozenset((0, x)) in E}
    assert len(N) == d and m not in N
    miss = [frozenset((a, b)) for a in range(1, m + 1) for b in range(a + 1, m + 1) if frozenset((a, b)) not in E]
    assert len(miss) == e and len(set().union(*miss)) == 2 * e and all(x <= N for x in miss)


def systems(m, d, e, fam):
    E = graph_of(tup(fam[0])); check_graph(m, d, e, E)
    out = []
    for o in fam:
        s = tup(o); err = system_errors(m + 1, E, s); assert not err, err
        out.append(terminal_matching(s))
    return out


def run(m, mats):
    sts = [(v, s) for v in range(m + 1) for s in (-1, 1)]; ix = {s: i for i, s in enumerate(sts)}
    L = sorted({tuple(ix[a[s]] for s in sts) for a in mats})
    inp = "%d %d\n" % (len(sts), len(L)) + "\n".join(" ".join(map(str, a)) for a in L)
    r = subprocess.run(["nice", "-n", "19", str(HERE / "famflex"), "all" if m <= 8 else str(RANDOM)], input=inp,
                       capture_output=True, text=True).stdout.split()
    return int(r[0]), int(r[1])


R = lambda m, bl: [refl(b, m) for b in bl]
DEL = {(r[0], r[1]): r for r in deletion_rows()}
P = {(m, len(a)): bl for (k, m, a), bl in SIDES.items() if k == "P"}
F11 = FPLUS[11]
Bten35 = [OUTER] + variant("lcl:ten", 3, ("0", "$35$"))


def smalldelete(m, d):
    """lcl:small with R = the remaining blocks of F_m and F_m^+"""
    F = SIDES["F", m, ""]
    assert [set(o.values()) for o in F[1]] == [{"31", "412"}, {"312", "41"}]
    assert [set(o.values()) for o in F[2]] == [{"5132", "61423"}, {"51423", "6132"}]
    low = []
    for l2, l3 in ((("2", "321"), ("21", "32")) if d == 2 else (("2", "3201"), ("201", "32"))):
        for f in permutations("456"):
            x3, x2, x0 = f
            a3 = x3 + ("103" if d == 2 else "1203")
            for a2, a0 in ((x2 + "12", x0 + "14230"), (x2 + "142", x0 + "1230")):
                if len(set(a2)) == len(a2) and len(set(a0)) == len(a0):
                    low += neg([" ".join(["0", "1", l2, l3, a3, a2, a0])])
    return [low] + F[3:] + FPLUS[m]


def build(m, d, e):
    """-> (label, blocks)"""
    if e == 0:
        if m <= 5:
            if (m, d) == (4, 2): return "A2:fourfive", None
            if (m, d) == (5, 1): return "A2:fourfive", five_one()
            key = (m, LET[1:d + 1])
            return "A2:nearfour" if d == m - 1 else "A2:fourfive", [OUTER, refl(OUTER, m), INNER[key][0]]
        if d == 1: return "A2:leafshort", SIDES["F", m, ""] + FPLUS[m]
        if d == m - 1: return "A2:nearsix", C[m] + R(m, C[m])
        if m <= 10: return "A2:contacts", P[m, d] + R(m, C[m])
        if d == 2:
            F = [list(b) for b in SIDES["F", 11, ""]]; G = [list(b) for b in F11]
            F[-1] = [{k: w.replace("B1A", "B10A") if k == (11, -1) else w for k, w in o.items()} for o in F[-1]]
            assert all(o[11, -1].startswith("B10A") for o in F[-1])
            G[-1] = [{k: "0A" + w[1:] if k == (0, 1) else w for k, w in o.items()} for o in G[-1]]
            return "A2:contacts", F + G
        return "A2:contacts", [OUTER, B12[0]] + variant("lcl:twelve", 2, ("67" if d == 3 else "678", "---")) + F11
    if d in (2, 3):
        if m == 6: return "A2:sixlow", None
        if m == 7: return "A2:sevenlow", [sevenlow(d)] + FPLUS[7]
        return "A2:smalldelete", smalldelete(m, d)
    if m == 11:
        L = [OUTER, B12[0]] + variant("lcl:twelve", 2, ("678", "$17$"))
        return "A2:eleven", L + (F11 if e == 1 else R(11, Bten35) + F11[4:])
    if m == 6 and e == 2: return "A2:sixtwo", None
    if m == 7 and e == 3: return "A2:seventhree", seventhree() + R(7, seventhree())
    _, _, O, _, J, Jr, _ = DEL[m, d]
    one = J if len(J) == 1 else ["13"]
    l, r = {1: (one, []), 2: (one, ["13"])}.get(e, (None, None))
    if e == 3: l, r = (J, ["13"]) if len(J) == 2 else (J, Jr)
    if e == 4: l, r = J, Jr
    assert len(l) + len(r) == e
    side = lambda O, J: SIDES["D", m, (O or "-") + ";" + ",".join(J)] if J else C[m]
    return "A2:delete", side(O, l) + R(m, side("", r))


def dependent(m, d, e):
    """families that depend on M (m=6)"""
    r = {}
    if e == 1:
        fams = [systems(6, d, e, product_block([b] + FPLUS[6])) for b in sixlow(d)]
    else:
        left = SIDES["D", 6, ("2" if d == 4 else "-") + ";13"]
        fams = [systems(6, d, e, product_block(left + [refl(b, 6)])) for b in sixtwo()]
    cnt = Counter(); bad = 0
    for M in all_matchings([(v, s) for v in range(7) for s in (-1, 1)]):
        if e == 1:
            if M[1, -1] == (2, -1): k = 0
            else:
                a, b = M[1, -1], M[2, -1]          # contraction of {1^-,2^-}
                k = 2 if M[0, -1] == (3, -1) or {a, b} == {(0, -1), (3, -1)} else 1
        else:
            z = lambda i: (6 - i, 1)
            k = 0 if M[z(0)] != z(1) else 1 if M[z(2)] != z(3) else 2
        cnt[k] += 1
        bad += not any(closes(A, M) for A in fams[k])
    return sum(cnt.values()), bad, dict(cnt)


# coverage table of the text
COV = {}
for r in table("A2:coverage"):
    if not r[0]:
        assert "seventhree" in r[4] and "$e=3$" in r[4]; COV[7, 6, 3] = "A2:seventhree"; continue
    for m in re.findall(r"\d+", r[0]):
        m = int(m)
        s = r[1].strip("$").replace(r"\ldots", "..").replace("m-1", str(m - 1)).replace("m-2", str(m - 2))
        ds = range(int(s.split(",..,")[0]), int(s.split(",..,")[1]) + 1) if ".." in s else map(int, s.split(","))
        for d in ds:
            for e in range(d // 2 + 1):
                c = r[2 + min(e, 2)]
                lab = re.findall(r"\\cref\{(.*?)\}", c)
                if m >= 6 or e == 0:
                    assert (m, d, e) not in COV or e == 3
                    COV.setdefault((m, d, e), lab[0] if lab else None)
inst = [(m, d, e) for m in range(4, 12) for d in range(1, {10: 3, 11: 4}.get(m, m - 1) + 1)
        for e in range((d // 2 if m >= 6 else 0) + 1)]
COV[7, 6, 3] = "A2:seventhree"
assert set(inst) == set(COV), set(inst) ^ set(COV)
tot = Counter()
for m, d, e in inst:
    lab, bl = build(m, d, e)
    assert COV[m, d, e] == lab, (m, d, e, lab, COV[m, d, e])
    if bl is None and m == 6:
        t, b, x = dependent(m, d, e); note = "cases %s" % x
    else:
        fam, n = ([s for s, _ in halving42()], 16) if bl is None else family(bl)
        t, b = run(m, systems(m, d, e, fam)); note = "%d systems%s" % (n, "" if n == len(fam) else " (random %d used)" % len(fam))
    print("m=%d d=%d e=%d %-16s exterior matchings %d, not closed %d, %s [%ds]" % (m, d, e, lab, t, b, note, time.time() - T0), flush=True)
    tot["instances"] += 1; tot["bad"] += b
# the sides Q_m(Y) with F_m^+
for (k, m, a), bl in sorted(SIDES.items(), key=lambda x: x[0][1]):
    if k == "Q":
        fam, n = family(bl + FPLUS[m]); E = graph_of(tup(fam[0]))
        want = {frozenset((x, y)) for x in range(1, m + 1) for y in range(x + 1, m + 1)} | {frozenset((0, 1))}
        assert E == want - {frozenset((1, int(y))) for y in a}
        mats = []
        for o in fam:
            assert not system_errors(m + 1, E, tup(o)); mats.append(terminal_matching(tup(o)))
        t, b = run(m, mats); tot["Q"] += 1; tot["bad"] += b
        print("Q_%d(%s): exterior matchings %d, not closed %d" % (m, a, t, b), flush=True)
print("TOTAL", dict(tot))
