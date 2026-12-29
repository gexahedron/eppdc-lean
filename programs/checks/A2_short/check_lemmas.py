"""(a) A2:blocks and A2:halving by brute force on random small instances; (b) the linking hypothesis of A2:blocks
for the product behind every instance of the coverage table and every Q_m(Y); (c) exhaustive flexibility test
(all systems, C++ flex) of the orders with at most six vertices."""
import random, subprocess
from itertools import combinations
from model import *
import eppdc_check as ec
random.seed(5)
W = lambda w: "".join(LET[v] for v in w)


def classes(b, i):
    o, par = b[i], {}
    def f(x):
        while par.setdefault(x, x) != x: x = par[x]
        return x
    for q in b:
        ch = [s for s in o if o[s][-1] != q[s][-1]]
        if len(ch) == 2 and o[ch[0]][-1] == q[ch[1]][-1] and o[ch[1]][-1] == q[ch[0]][-1]:
            par[f(o[ch[0]][-1])] = f(o[ch[1]][-1])
    return f


def linked(blocks, V):
    """for every choice of options the exchange graphs of the blocks together connect V"""
    parts = []
    for b in blocks:
        s = set()
        for i in range(len(b)):
            f = classes(b, i); s.add(frozenset((v, f(v)) for v in V if f(v) != v))
        parts.append(s)
    for c in product(*parts):
        cls = {v: v for v in V}
        for es in c:
            for a, z in es:
                x, y = cls[a], cls[z]
                if x != y: cls = {v: x if k == y else k for v, k in cls.items()}
        if len(set(cls.values())) > 1: return False
    return True


def lemma_blocks(trials):
    hit = fail = 0
    for _ in range(trials):
        n = random.choice((3, 4, 4, 4))
        E = [e for e in combinations(range(n), 2) if random.random() < .75]
        if not E: continue
        sts = ec.starts(n); arms = {s: [W(a) for a in ec.all_arms(n, E, s)] for s in sts}
        g = ec.all_systems(n, E); sysm = None
        for k, x in enumerate(g):
            if random.random() < .1 or sysm is None: sysm = x
            if k > 60: break
        if sysm is None: continue
        k = random.choice((1, 2, 2, 3)); col = {s: random.randrange(k) for s in sts}
        blocks = []
        for c in range(k):
            T = [s for s in sts if col[s] == c]
            if not T: continue
            ref = [W(sysm[s]) for s in T]; I = inv(ref); en = Counter(w[-1] for w in ref); opts = []
            def rec(i, cur, J, e):
                if len(opts) > 2000: return
                if i == len(T):
                    if J == I and e == en: opts.append(dict(zip(T, cur)))
                    return
                for w in arms[T[i]]:
                    J2 = J + inv([w])
                    if e[w[-1]] < en[w[-1]] and all(J2[p] <= I[p] for p in J2):
                        e2 = Counter(e); e2[w[-1]] += 1; rec(i + 1, cur + [w], J2, e2)
            rec(0, [], Counter(), Counter())
            if len(opts) > 1 and random.random() < .25: opts = random.sample(opts, random.randint(1, len(opts)))
            blocks.append(opts or [dict(zip(T, ref))])
        V = [LET[v] for v in range(n)]
        cnt = 1
        for b in blocks: cnt *= len(b)
        if cnt > 3000 or not linked(blocks, V): continue
        P = [{s: tuple(VAL[c] for c in w) for s, w in o.items()} for o in product_block(blocks)]
        assert not any(ec.system_errors(n, E, p) for p in P[:50])
        hit += 1; ok, _ = ec.family_flexible([ec.terminal_matching(p) for p in P], sts); fail += not ok
    return hit, fail


def rand_list(ports, r):
    if r == 0: return [[frozenset(ports)]]
    a, b, c = random.sample(ports, 3)
    return ([[frozenset((a, b))] + x for x in rand_list([p for p in ports if p not in (a, b)], r - 1)] +
            [[frozenset((a, c))] + x for x in rand_list([p for p in ports if p not in (a, c)], r - 1)])


def lemma_halving(trials):
    for _ in range(trials):
        r = random.choice((1, 2, 3, 4)); L = rand_list(list(range(2 * r + 2)), r)
        ms = [{x: y for p in l for x, y in (tuple(p), tuple(p)[::-1])} for l in L]
        assert ec.family_flexible(ms, list(range(2 * r + 2)))[0], L
    return trials


if __name__ == "__main__":
    h, f = lemma_blocks(15000); print("A2:blocks: %d random instances satisfy the hypotheses, %d failures" % (h, f), flush=True); assert h > 50 and not f
    print("A2:halving: %d random lists, no failure" % lemma_halving(40), flush=True)
    import io, contextlib
    src = (HERE / "check_exterior.py").read_text().split("tot = Counter()")[0]
    ns = {"__file__": str(HERE / "check_exterior.py"), "__name__": "ce"}; exec(compile(src, "ce", "exec"), ns)
    k = 0
    for m, d, e in ns["inst"]:
        lab, bl = ns["build"](m, d, e)
        if bl is not None: assert linked(bl, LET[:m + 1]), (m, d, e); k += 1
    for (t, m, a), bl in SIDES.items():
        if t == "Q": assert linked(bl + FPLUS[m], LET[:m + 1]); k += 1
    print("linking hypothesis verified at every member for %d products" % k, flush=True)
    flex = HERE.parent / "flex"
    for m, d, e in ns["inst"]:
        if m <= 5:
            bl = ns["build"](m, d, e)[1]
            s = halving42()[0][0] if bl is None else product_block(bl)[0]
            E = sorted("".join(map(str, p)) for p in inv(s.values()))
            out = subprocess.run(["nice", "-n", "19", str(flex), "one", str(m + 1)] + E, capture_output=True, text=True, timeout=1500).stdout.strip()
            print("m=%d d=%d all systems of the order:" % (m, d), out, flush=True); assert out.endswith("flexible 1")
