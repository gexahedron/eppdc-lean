"""Checks for Section 'Arms, systems and flexible orders' (part 03_systems).
Run:  nice -n 19 python3 check_systems.py        (from any directory)
"""
import os, random, re, sys, time
from collections import Counter
from itertools import combinations
from math import gcd
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(HERE))
import eppdc_check as ec
TEX = os.path.join(HERE, '..', '..', 'parts', '03_systems.tex')


def graphs(n):
    pairs = list(combinations(range(n), 2))
    for mask in range(1 << len(pairs)):
        yield [e for k, e in enumerate(pairs) if mask >> k & 1]


def spans(n, edges, rng=None):
    """The procedure of lem:spans; rng shuffles edges of equal span."""
    es = list(edges)
    if rng:
        rng.shuffle(es)
    es.sort(key=lambda e: -abs(e[0] - e[1]))
    slot = {s: s for s in ec.starts(n)}          # slot -> owner
    W = {s: [s[0]] for s in ec.starts(n)}
    for a, b in es:
        u, v = min(a, b), max(a, b)
        p, q = slot[u, 1], slot[v, -1]
        W[p].append(v); W[q].append(u)
        slot[v, -1], slot[u, 1] = p, q
    return {s: tuple(w) for s, w in W.items()}, {o: s for s, o in slot.items()}


def zigzag(w):
    return all(min(w[j-2], w[j-1]) < w[j] < max(w[j-2], w[j-1]) for j in range(2, len(w)))


def check_spans(n, edges, W, pi):
    assert not ec.system_errors(n, edges, W)
    assert sorted(pi.values()) == sorted(ec.starts(n))
    for s, w in W.items():
        assert zigzag(w)
        assert pi[s][0] == w[-1]
        assert pi[s] == (s if len(w) == 1 else (w[-1], -1 if w[-2] < w[-1] else 1))
    A = ec.terminal_matching(W)
    inv = {t: s for s, t in pi.items()}
    assert all(A[inv[v, -1]] == inv[v, 1] for v in range(n))


def cover(n, W):
    return [W[v, -1][::-1] + W[v, 1][1:] for v in range(n)]


def canon(w):
    return min(w, w[::-1])


def nbr_list(n, adj, v):
    return [(v + k) % n for k in range(1, n) if (v + k) % n in adj[v]]


def circle_cover(n, adj):
    """R(vu_i) is paired at v with L(vu_{i+1}); follow the chains."""
    mate = {}
    for v in range(n):
        u = nbr_list(n, adj, v)
        for a, b in zip(u, u[1:]):
            mate[v, 'R', frozenset((v, a))] = ('L', b)
            mate[v, 'L', frozenset((v, b))] = ('R', a)
    out, seen = [(v,) for v in range(n) if not adj[v]], set()
    for v in range(n):
        for w in adj[v]:
            for c in 'LR':
                if (v, c, frozenset((v, w))) in mate or (c, frozenset((v, w))) in seen:
                    continue
                word, copy, x = [v], c, w
                while True:
                    seen.add((copy, frozenset((word[-1], x))))
                    word.append(x)
                    nx = mate.get((x, copy, frozenset(word[-2:])))
                    if nx is None:
                        break
                    copy, x = nx
                out.append(tuple(word))
    assert len(seen) == sum(map(len, adj)), 'closed chain'
    return out


def check_agree(n, edges, W):
    adj = [set() for _ in range(n)]
    for a, b in edges:
        adj[a].add(b); adj[b].add(a)
    P = cover(n, W)
    ends = [Counter() for _ in range(n)]
    trans = [Counter() for _ in range(n)]
    for p in P:
        if len(p) > 1:
            ends[p[0]][p[1]] += 1; ends[p[-1]][p[-2]] += 1
            for a, v, b in zip(p, p[1:], p[2:]):
                trans[v][frozenset((a, b))] += 1
    for v in range(n):
        u = nbr_list(n, adj, v)
        if u:
            assert ends[v] == Counter([u[0], u[-1]])
            assert trans[v] == Counter(frozenset(t) for t in zip(u, u[1:]))
    assert Counter(map(canon, P)) == Counter(map(canon, circle_cover(n, adj)))


def cycle_through_all(n, pairs):
    adj = {v: [] for v in range(n)}
    for a, b in pairs:
        adj[a].append(b); adj[b].append(a)
    assert all(len(x) == 2 for x in adj.values())
    seen, st = {0}, [0]
    while st:
        for y in adj[st.pop()]:
            if y not in seen:
                seen.add(y); st.append(y)
    return len(seen) == n


def check_eppdc(n, edges, P):
    E = ec.norm_edges(edges)
    assert all(ec.is_path(E, p) and len(p) > 1 for p in P)
    assert Counter(frozenset(e) for p in P for e in zip(p, p[1:])) == Counter({e: 2 for e in E})
    assert cycle_through_all(n, [(p[0], p[-1]) for p in P])


def connected(vs, edges):
    vs = set(vs)
    if not vs:
        return False
    seen, st = set(), [min(vs)]
    while st:
        x = st.pop()
        if x in seen:
            continue
        seen.add(x)
        for a, b in edges:
            if a in vs and b in vs and x in (a, b):
                st.append(a + b - x)
    return seen == vs


def t1():
    c = 0
    rng = random.Random(1)
    for n in range(1, 7):
        for E in graphs(n):
            W, pi = spans(n, E)
            check_spans(n, E, W, pi); check_agree(n, E, W); c += 1
            assert (W, pi) == spans(n, E, rng)
    print('spans + agree, all ordered graphs on <= 6 vertices:', c, 'ok')
    r = 0
    for _ in range(400):
        n = rng.randint(7, 40); p = rng.random()
        E = [e for e in combinations(range(n), 2) if rng.random() < p]
        W, pi = spans(n, E)
        assert (W, pi) == spans(n, E, rng)
        check_spans(n, E, W, pi); check_agree(n, E, W); r += 1
    print('spans + agree, random ordered graphs on 7..40 vertices:', r, 'ok')


def t2():
    for n in range(3, 41):
        z = [(-1) ** j * ((j + 1) // 2) for j in range(n)]
        assert sorted(z) == list(range(-(n // 2), (n + 1) // 2))
        T = lambda i: tuple((x + i) % n for x in z)
        if n % 2:
            P = [T(i) for i in range(n)]
        else:
            r = n // 2
            Q = [T(i) for i in range(r)]
            sg = lambda x: x if x < r else r + (x - r + 1) % r
            P = Q + [tuple(map(sg, q)) for q in Q]
            cyc = [y for i in range(r) for y in (r + i, i)]
            assert Counter(frozenset((p[0], p[-1])) for p in P) == \
                Counter(frozenset((cyc[k], cyc[(k + 1) % n])) for k in range(n))
        check_eppdc(n, list(combinations(range(n), 2)), P)
    print('complete graphs 3 <= n <= 40: 38 ok')


def t3():
    tex = open(TEX).read()
    tab = tex[tex.index(r'\midrule'):tex.index(r'\bottomrule')]
    rows = [r for r in tab.split(r'\\') if r'\txt' in r]
    assert len(rows) == 3
    forms = set()
    for row in rows:
        cells = [[tuple(int(c) - 1 for c in w) for w in re.findall(r'\\txt\{(\d+)\}', cell)]
                 for cell in row.split('&')]
        _, E, P, C = cells
        check_eppdc(4, E, P)
        c = C[0]
        assert Counter(frozenset(e) for e in zip(c, c[1:])) == \
            Counter(frozenset((p[0], p[-1])) for p in P)
        forms.add(tuple(sorted(Counter(x for e in E for x in e).values())))
    # connected graphs on 4 vertices are determined here by their degree sequence
    allf = {tuple(sorted(Counter(x for e in E for x in e).values()))
            for E in graphs(4) if connected(range(4), E) and len(E) > 3}
    assert allf == forms | {(3, 3, 3, 3)}
    print('table parsed from the part file: 3 rows ok; case list on 4 vertices complete')


def t3b():
    c = 0
    for n in range(3, 8):
        pairs = list(combinations(range(n), 2))
        bit = {p: 1 << k for k, p in enumerate(pairs)}
        for mask in range((1 << len(pairs)) - 1):
            nb = [0] * n
            for (a, b), k in bit.items():
                if mask & k:
                    nb[a] |= 1 << b; nb[b] |= 1 << a

            def conn(vs):
                seen = fr = vs & -vs
                while fr:
                    x = fr.bit_length() - 1
                    fr &= ~(1 << x)
                    new = nb[x] & vs & ~seen
                    seen |= new; fr |= new
                return seen == vs
            full = (1 << n) - 1
            if not conn(full):
                continue
            c += 1
            assert any(nb[x] | 1 << x != full and conn(full & ~(1 << x)) for x in range(n)), (n, mask)
    print('eligible vertex, connected non-complete labelled graphs on <= 7 vertices:', c, 'ok')


def t4():
    tot = g = 0
    for n in range(1, 6):
        for E in graphs(n):
            deg = Counter(x for e in E for x in e)
            g += 1
            low = n >= 2 and deg[0] == n - 1
            high = n >= 2 and deg[n - 1] == n - 1
            for S in ec.all_systems(n, E):
                tot += 1
                on = Counter(x for w in S.values() for x in w)
                assert all(on[u] == deg[u] + 2 for u in range(n))
                if low or high:
                    A = ec.terminal_matching(S)
                    assert not low or A[0, -1] == (1, -1)
                    assert not high or A[n - 1, 1] == (n - 2, 1)
                if n <= 4:
                    P = cover(n, S)
                    M0 = {(v, s): (v, -s) for v in range(n) for s in (-1, 1)}
                    assert ec.closes(ec.terminal_matching(S), M0) == \
                        cycle_through_all(n, [(p[0], p[-1]) for p in P])
    print('d(u)+2 and universal extremes:', tot, 'systems on', g, 'ordered graphs (n <= 5) ok')


def t5():
    """lem:zigzag and reversal by brute force."""
    c = 0
    for n in range(2, 7):
        E = list(combinations(range(n), 2))
        for s in ec.starts(n):
            for w in ec.all_arms(n, E, s):
                if len(w) < 2 or not zigzag(w):
                    continue
                lo, hi = sorted(w[-2:])
                for t in ((w[-1], 1), (w[-1], -1)):
                    for q in ec.all_arms(n, E, t):
                        if all(lo < x < hi for x in q[1:]):
                            assert ec.is_arm(E, s, w + q[1:]); c += 1
    print('lem:zigzag on complete ordered graphs, n <= 6:', c, 'continuations ok')
    for n in range(1, 5):
        for E in graphs(n):
            R = [(n - 1 - a, n - 1 - b) for a, b in E]
            assert ec.order_flexible(n, E)[0] == ec.order_flexible(n, R)[0]
            if n >= 2 and len(E) == n * (n - 1) // 2:
                assert not ec.order_flexible(n, E)[0]
    print('reversal and non-flexibility of cliques, n <= 4: ok')


if __name__ == '__main__':
    for f in (t1, t2, t3, t3b, t5, t4):
        t = time.time(); f(); print('   %.1fs' % (time.time() - t), flush=True)
