"""Every table and every inventory of A3_double.tex, parsed from the saved file."""
from model import *
bad = []; n = 0
def ck(c, *what):
    global n; n += 1
    if not c: bad.append(what); print("FAIL", *what)
def exch(a, b):
    d = [i for i in range(len(a)) if a[i] != b[i]]
    return frozenset((a[d[0]], b[d[0]])) if len(d) == 2 and a[d[0]] == b[d[1]] and a[d[1]] == b[d[0]] else None
def okneg(o): return all(len(set(w)) == len(w) and max(w) == w[0] == p[0] for p, w in o.items())
def pinv(s):
    c = Counter()
    for i, r in enumerate(s.split("/")):
        for x in r:
            if x != "-": c[i, VAL[x]] += 1
    return c
# double:t-low
rows = {}
for nme in PART:
    opts = {"": part(nme)} if nme != "III" else {pq: part3(*pq) for pq in [("7126", "81"), ("8126", "71"), ("726", "81"), ("826", "721"), ("726", "821")]}
    for pq, os in opts.items():
        I = inv(os[0].values()); rows[nme, pq] = I
        for o, l in zip(os, LAST[nme]):
            order = sorted(o, key=lambda p: p[0])
            if nme == "III":
                i, j = VAL[pq[0][0]], VAL[pq[1][0]]; order = [(3, -1), (4, -1), (5, -1), (6, -1), (i, -1), (j, -1)]
            ck(okneg(o), "word", nme, pq); ck(inv(o.values()) == I, "inv", nme, pq)
            ck("".join(str(o[p][-1]) for p in order) == l, "last", nme, pq, l)
# inventories printed in the proof of double:bounds
b = [r for r in table(r"\case{Inventories}", label=False) if r != "--"]
def pt(nme): return [frozenset()]
for r in b:
    I = pinv(txt(r[2])[0])
    if r[0] == "$\\mathcal B_{12}$":
        idx = {"$3,\\ldots,6$": [2, 3], "$7,8$": [4], "$9,10,11$": [5]}[r[1]]
        ck(I == sum((inv(B12[i][0].values()) for i in idx), Counter()), "B12 row", r)
    elif r[0].startswith("III"):
        t = txt(r[0]); ck(len(t) in (2, 4), r)
        for pq in zip(t[::2], t[1::2]): ck(rows["III", pq] == I, "III", pq)
    else: ck(rows[r[0], ""] == I, r[0])
ck(len(b) == 3 + 2 + 3 + 4, "rows", len(b))
# cyclic exchanges
for r in table(r"\case{Exchanges}", label=False):
    L = LAST[r[0]]
    for i in range(4): ck(exch(L[i], L[(i + 1) % 4]) == frozenset(re.findall(r"\d", r[1 + i])), "exch", r[0], i)
for p in ("IV", "V", "VI", "VII"): ck(exch(*LAST[p]) == frozenset("46"), "exch", p)
# boundaries
for de in range(8):
    fac = boundary(de); full = [{k: w for o in c for k, w in o.items()} for c in product(*fac)]
    want = Counter(inv(w for f in B12 for w in f[0].values()))
    for x in X[de]: want[1, x] -= 2
    want = +want
    ck(len(X[de]) == de, "size", de)
    for o in full:
        ck(sorted(p[0] for p in o) == list(range(12)) and okneg(o) and inv(o.values()) == want, "boundary", de)
        ck(Counter(w[-1] for w in o.values()) == Counter({0: 2, 1: 2, 2: 2, 3: 2, 4: 2, 5: 1, 6: 1}), "ends", de)
    # connects {0,1,2,3,4,6}
    seqs = {tuple(o[i, -1][-1] for i in range(12)) for o in full}
    for s in seqs:
        G = {}
        for t in seqs:
            e = exch(s, t)
            if e: a, c = e; G.setdefault(a, set()).add(c); G.setdefault(c, set()).add(a)
        comp, st = {0}, [0]
        while st:
            for y in G.get(st.pop(), ()):
                if y not in comp: comp.add(y); st.append(y)
        ck({0, 1, 2, 3, 4, 6} <= comp, "connect", de, s)
    print("delta", de, "members", len(full))
# groups: neighbour table
for H, c in ((2, "12"), (4, "16")):
    pass
nb = table("lists the neighbours of the former letters", label=False)
for r in nb:
    for col, (H, k) in enumerate([("12", ""), ("12", "TV"), ("16", ""), ("16", "TV")]):
        got = "".join(sorted(x for w in GROUPS[H, k] for a, b_ in zip(w, w[1:]) for x, y in ((a, b_), (b_, a)) if y == r[0]))
        wantd = txt(r[1 + col])[0] if txt(r[1 + col]) else ""
        got = got.replace("X", "") if "X" not in got else "X" * got.count("X") + got.replace("X", "")
        ck(got == wantd, "neigh", r[0], H, k, got, wantd)
for H in ("12", "16"):
    for i in range(4):
        o, w = GROUPS[H, ""][i], GROUPS[H, "TV"][i]
        ck(o[0] == w[0] and o[-1] == w[-1] and len(set(w)) == len(w) and set(w) - set(o) <= ({"U"} if i == 3 else set()), "prefix", H, i)
        ck(all(sum(ch.isdigit() for ch in p) == 1 for p in zip(w, w[1:])), "digits", H, i)
ref = {(k[0], k[1]): v for k, v in A1.LG.items()}
for H in ("12", "16"): ck(ref[H, ""] == GROUPS[H, ""], "A1 prefixes", H)
# special
for k, bl in SPECIAL.items():
    for b_ in bl:
        I = pinv(b_[0][2])
        for o, l, _ in b_:
            ck(okneg(o) and inv(o.values()) == I, "special", k); ck("".join(str(o[p][-1]) for p in sorted(o)) == l, "special last", k)
        L = [x[1] for x in b_]; print(k, [("".join(sorted(exch(L[i], L[(i + 1) % len(L)])))) for i in range(len(L))])
for r in table(r"\case{Words and inventories}", label=False):
    Y = txt(r[0])[0]; m = 7 if Y == "356" else 6
    bl, E, _ = leaf_short(m, len(Y))
    for s, col in ((-1, 1), (1, 2)):
        ck(inv(w for b_ in bl for p, w in b_[0].items() if p[1] == s) == pinv(txt(r[col])[0]), "balance", Y, s)
ck(all(inv(o.values()) == pinv("1/47/4677/5567/5") for o in SEVEN), "seven")
ck(inv(W(x) for x in ("1726354", "0173425")) == pinv("1/77/4567/4567/5"), "seven old")
ck(all(inv(W(x) for x in p) == pinv("1/77/4567/4567/5") for p in [("1726354", "0173425"), ("1726345", "0173524")]), "seven old")
# direct tables
for (m, d), rs in DIRECT.items():
    C = set(range(2, d + 1)) | {m}; E = {(a, b_) for b_ in range(3, m + 1) for a in range(2, b_)} | {(1, x) for x in C}
    L = [r[1] for r in rs]
    for S, l, ex in rs:
        ck(not unit_errors(1, range(2, m + 1), E, S), "direct", m, d, l); ck("".join(str(w[-1]) for w in S.values()) == l, "direct last", l)
        have = {exch(l, t) for t in L} - {None}
        ck(all(frozenset(e) in have for e in ex), "direct exch", l, ex)
        comp = {"1"}
        for _ in range(m):
            for e in ex:
                if set(e) & comp: comp |= set(e)
        ck(len(comp) == m, "direct connect", l)
        if m == 5: ck(m in S[F1], "visits 5", l)
    print("direct", m, d, len(rs), "rows")
# coverage table against kind()
print("checks", n, "failures", len(bad))
