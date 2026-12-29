"""Runs the case analysis of part 09_cuts_b on all connected graphs with 5, 6, 7 vertices, all cut vertices v and all
admissible roots x, asserts every hypothesis used in the text, and tests the resulting orders for flexibility with
flexd (compile: g++ -O2 -std=c++17 -o flexd flexd.cpp).   Run:  nice -n 19 python3 check_orders.py [nmax]
Orders of smaller pieces are found by brute force; for n <= 6 every flexible order of a piece is used in turn, for
n = 7 the first two.  The first/last position of x is asserted for every order."""
import sys, os, subprocess, itertools, collections
import networkx as nx
from networkx.generators.atlas import graph_atlas_g
HERE = os.path.dirname(os.path.abspath(__file__))
srv = subprocess.Popen([os.path.join(HERE, 'flexd')], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
cache = {}
def flex(G, order, mode='F'):
    r = {v: i for i, v in enumerate(order)}
    key = mode + ' %d ' % len(order) + ' '.join(sorted('%d%d' % tuple(sorted((r[a], r[b])))
          for a, b in G.edges if a in r and b in r))
    if key not in cache:
        srv.stdin.write(key + '\n'); srv.stdin.flush(); cache[key] = int(srv.stdout.readline())
    return cache[key] == 1
conn = lambda G, S: len(S) > 0 and nx.is_connected(G.subgraph(S))
def eligible(G, S, x):
    S = set(S); return conn(G, S) and conn(G, S - {x}) and any(w != x and not G.has_edge(x, w) for w in S)
LIM = [None]
def orders(G, S, first=None, last=None, mode='F'):
    mid = [v for v in sorted(S, key=str) if v != first and v != last]; out = []
    for p in itertools.permutations(mid):
        o = ([first] if first is not None else []) + list(p) + ([last] if last is not None else [])
        if flex(G, o, mode):
            out.append(o)
            if LIM[0] and len(out) >= LIM[0]: break
    return out
def rooted(G, S, first=None, last=None):
    """flexible orders supplied by the induction hypothesis or the small trees, hypotheses asserted"""
    r = first if first is not None else last; S = set(S)
    assert len(S) < G.number_of_nodes() + (LEAF in S)
    if len(S) >= 5: assert eligible(G, S, r), ('not eligible', S, r)
    else:
        T = G.subgraph(S); assert len(S) in (3, 4) and nx.is_tree(T) and T.degree(r) == 1, ('small', S, r)
    o = orders(G, S, first, last); assert o, ('no flexible order', S, first, last); return o
def pair_ok(G, D, a, b):
    assert G.has_edge(a, b)
    c = [z for z in D if G.has_edge(z, a) or G.has_edge(z, b)]
    ex = lambda z, p, q: G.has_edge(z, p) and not G.has_edge(z, q)
    i = any(ex(z, a, b) for z in c) and (ex(c[-1], a, b) or ex(c[-1], b, a))
    ii = any(ex(z, a, b) for z in c) and len(c) >= 2 and G.has_edge(c[-1], a) and G.has_edge(c[-1], b) and ex(c[-2], b, a)
    return i or ii
def pair(G, Ds, a, b):
    out = []
    for D in Ds:
        assert pair_ok(G, D, a, b), ('pair', D, a, b); out.append(D + [a, b])
    return out
def greatest(G, Ds, R, h=None):
    """append R; the greatest old neighbour must be h"""
    out = []
    for D in Ds:
        nb = [z for z in D if any(G.has_edge(z, r) for r in R)]
        assert h is None or nb[-1] == h; k = nb[-1]
        for t in rooted(G, set(R) | {k}, first=k): out.append(D + t[1:])
    return out
LEAF = 'zz'
def Bside(G, B, v):
    """orders of B - to the left of v's other branches - for cut gluing, and whether B is a triangle"""
    if len(B) == 3 and G.subgraph(B).number_of_edges() == 3:
        o = [z for z in B if z != v]; return [o + [v]], True
    H = nx.Graph(G.subgraph(B)); H.add_edge(v, LEAF)
    return [o[:-1] for o in rooted(H, set(B) | {LEAF}, last=LEAF)], False
def glue(G, B, v, D, kind, x, Dord):
    """Dord: list of orders of D ending at x, valid for the kind"""
    B = set(B); D = set(D); assert not any(G.has_edge(b, d) for b in B - {v} for d in D)
    bs, tri = Bside(G, B, v); cont = sum(G.has_edge(v, d) for d in D); assert cont >= (2 if tri else 1)
    assert Dord
    for o in Dord:
        assert o[-1] == x and set(o) == D
        if kind == 'plain': assert flex(G, o)
        if kind == 'linked': assert flex(G, [v] + o, 'N')
        if kind == 'strong': assert flex(G, [v] + o, 'S'), ('strong fails', [v] + o)
    return [b + o for b in bs for o in Dord]
def strongs(G, v, D, x):
    r = [o[1:] for o in orders(G, set(D) | {v}, first=v, last=x, mode='S')]; assert r, ('no strong', v, D, x); return r
def complete(G, S): return all(G.has_edge(a, b) for a, b in itertools.combinations(S, 2))
def is_path(G, S):
    return nx.is_tree(G.subgraph(S)) and max(dict(G.subgraph(S).degree).values()) <= 2
def paw_lemma(G, B, v, J, x):
    s, t = [z for z in B if z != v]
    return [[x, s] + [v, t] + o[1:] for o in rooted(G, set(J) | {v}, first=v)]

# ---------------------------------------------------------------- section s:connectedcut
def long_case(G, v, x, Y, J, B):
    N = lambda z: set(G[z]); V = set(G); H = V - {x}; U = N(v) & J
    if not J <= N(x): return 'nonneighbour in J', glue(G, B, v, Y, 'plain', x, rooted(G, Y, last=x))
    if G.has_edge(v, x):
        if U != J:
            if len(B) == 3 and complete(G, B): return 'paw lemma', paw_lemma(G, B, v, J, x)
            return 'B+x then J', greatest(G, rooted(G, B | {x}, first=x), J, v)
        if complete(G, J): return 'clique Y', glue(G, B, v, Y, 'strong', x, strongs(G, v, Y, x))
        # two sweeps: order of J ending at a common neighbour
        if len(J) == 4 and not nx.is_tree(G.subgraph(J)):
            return 'two sweeps (order 4)', glue(G, B, v, Y, 'strong', x, strongs(G, v, Y, x))
        js = [o for o in orders(G, J) if o[-1] in U]
        return 'two sweeps', glue(G, B, v, Y, 'strong', x, [o + [x] for o in js])
    assert len(U) >= 2
    if U == J:
        if complete(G, J): return 'clique minus edge', glue(G, B, v, Y, 'linked', x, [sorted(J) + [x]])
        out = []
        for y, z in itertools.permutations(J, 2):
            if not G.has_edge(y, z): out += pair(G, rooted(G, H - {y}, last=z), y, x)
        return 'U=J pair', out
    cuts = {y for y in J if not conn(G, J - {y})}
    if U <= cuts:
        for y, t in itertools.permutations(U, 2):
            def split(y):
                C = [c for c in nx.connected_components(G.subgraph(J - {y})) if U - {y} <= c]
                return J - C[0] if C else None
            Ky, Kt = split(y), split(t)
            if Ky is None or Kt is None: continue
            assert not Ky & Kt and len(Ky) >= 2
            if len(Ky) == 3 and complete(G, Ky): continue
            return 'all cuts', greatest(G, rooted(G, {x} | (H - Ky), first=x), Ky)
        raise AssertionError('two triangles: needs n >= 8')
    assert len(J) == 4
    if complete(G, J):
        return 'J=K4', glue(G, B, v, Y, 'linked', x, [o[1:] for o in orders(G, Y | {v}, first=v, last=x)])
    out = []
    for y in U:
        for z in J - {y}:
            r = J - {y, z}
            if not G.has_edge(y, z) and conn(G, r | {v}): out += pair(G, rooted(G, H - {y}, last=z), y, x)
    if out: return 'J4 pair', out
    a, b = U; c, d = J - U
    if not (G.has_edge(a, c) and G.has_edge(b, d)): c, d = d, c
    assert G.has_edge(a, c) and G.has_edge(b, d) and G.has_edge(a, d) == G.has_edge(b, c)
    ad, cd = G.has_edge(a, d), G.has_edge(c, d)
    if ad != cd:
        pre = prefix_xyB(G, x, a, B, v); return 'J4 prefix', greatest(G, pre, {b, c, d}, v)
    assert ad and cd and not G.has_edge(a, b)
    if len(B) == 3 and complete(G, B):
        l, r = B - {v}; D = [[l, v, d, b, r, c]]
    else: D = [o + [d, b, c] for o in Bside(G, B, v)[0]]
    for o in D: assert flex(G, o), ('bridge-paw', o)
    return 'J4 diamond', pair(G, D, a, x)
def prefix_xyB(G, x, y, B, v):
    assert G.has_edge(x, y) and G.has_edge(y, v) and not G.has_edge(x, v)
    if len(B) == 3 and complete(G, B): bs = [[v] + [z for z in B if z != v]]
    else: bs = [o[::-1] for o in Bside(G, B, v)[0]]
    r = [[x, y] + b for b in bs]
    for o in r: assert flex(G, o), ('prefix', o)
    return r

# ---------------------------------------------------------------- section s:smallcut
def small_edge(G, v, x, Y, comps):
    j = next(iter(Y - {x})); assert G.has_edge(x, j) and G.has_edge(v, x) and G.has_edge(v, j)
    n = G.number_of_nodes(); units = []
    for C in comps:
        cont = [c for c in C if G.has_edge(v, c)]; o = orders(G, C) if len(C) != 2 else []
        if len(C) == 1: units.append(('flex', C, [[*C]], cont)); continue
        assert len(cont) >= 2
        if len(C) == 2: units.append(('bare', C, [sorted(C)], cont)); continue
        if o: units.append(('flex', C, o, cont)); continue
        if complete(G, C) or len(cont) == len(C):
            units.append(('strong', C, [q for z in cont for q in strongs(G, v, C, z)][:4], cont)); continue
        assert len(C) == 4
        if any(all(G.has_edge(u, w) for w in (C | {v}) - {u}) for u in C):
            q = [p[1:] for p in rooted(G, C | {v}, first=v)]
            for p in q: assert flex(G, [v] + p, 'N')
            units.append(('linked', C, q, cont)); continue
        # removal of an adjacent pair
        out = []
        for a, b in itertools.permutations(C, 2):
            K = C - {a, b}
            if G.has_edge(a, b) and conn(G, K | {v}) and complete(G, K) and any(G.has_edge(v, k) for k in K):
                out += [D + [a, b] for D in rooted(G, set(G) - {a, b}, first=x) if pair_ok(G, D, a, b)]
        assert out and n >= 7; return 'pair removal in C', out
    L0 = [x, j]; res = []
    def build(left, right):
        for ls in itertools.product(*[u[2] for u in left]):
            for rs in itertools.product(*[u[2] for u in right]):
                yield L0 + [z for o in ls for z in o[::-1]] + [v] + [z for o in rs for z in o]
    can1 = lambda u: u[0] in ('flex', 'linked')
    if len(units) == 1:
        tag = 'one comp, ' + ('double' if units[0][0] != 'linked' else 'linked single'); return tag, list(build([], units))
    units.sort(key=lambda u: (not can1(u), u[0] == 'strong'))
    if len(units) == 2: 
        if all(u[0] == 'bare' for u in units):
            c, d = [sorted(u[1]) for u in units]
            return 'three triangles', [[x, c[0], d[0], v, j, c[1], d[1]]]
        return 'two comps', list(build([], units))
    p = [1 if can1(u) else 2 for u in units]; r = sum(p)
    if r == 3: return 'three singles', list(build([], units))
    return 'move one unit left', list(build([units[0]], units[1:]))
def disconnected(G, v, x, Y, J, B):
    vx = G.has_edge(v, x); comps = [set(c) for c in nx.connected_components(G.subgraph(J))]
    if all(len(c) == 1 for c in comps):
        return ('K_{2,p}' if not vx else 'singletons, vx'), glue(G, B, v, Y, 'strong', x, [list(p) + [x] for p in itertools.permutations(sorted(J))])
    assert len(G) == 6; E = max(comps, key=len); c = next(iter(J - E)); w = next(iter(B - {v}))
    See = [e for e in E if G.has_edge(v, e)]
    if len(See) == 1:
        a = See[0]; b = next(iter(E - {a}))
        if not vx: D = [[w, v, a, b]]; assert flex(G, D[0]); return 'edge+pt, one contact', pair(G, D, c, x)
        return 'edge+pt, one contact, vx', glue(G, B, v, Y, 'strong', x, [[a, b, c, x]])
    out = []
    if not vx:
        for a in E:
            if G.has_edge(a, x): out += pair(G, rooted(G, set(G) - {x, a}, last=c), a, x)
        return 'edge+pt, star', out
    if not E <= set(G[x]):
        a = next(e for e in E if G.has_edge(x, e)); b = next(iter(E - {a}))
        return 'edge+pt, star, vx', pair(G, rooted(G, set(G) - {x, a}, last=b), a, x)
    a, b = E; return 'edge+pt, clique on top', glue(G, B, v, Y, 'strong', x, [[c, a, b, x], [c, b, a, x]])
def pairtest(G, v, x, B, y, p, q):
    assert G.has_edge(x, y) and G.has_edge(v, p) and G.has_edge(p, q) and (G.has_edge(p, y) or G.has_edge(p, x))
    assert G.has_edge(q, y) != G.has_edge(q, x) and any(G.has_edge(y, z) and not G.has_edge(x, z) for z in set(G) - {x, y})
    n = len(G)
    if n >= 7: return pair(G, rooted(G, set(G) - {x, y}, last=q), y, x)
    w = next(iter(B - {v})); D = [w, v, p, q] if not G.has_edge(v, q) else [w, p, v, q]
    if not G.has_edge(v, q): assert flex(G, D)
    assert pair_ok(G, D, y, x); return [D + [y, x]]
def J3(G, v, x, Y, J, B):
    N = lambda z: set(G[z]); A = N(x) & J; U = N(v) & J; vx = G.has_edge(v, x); n = len(G)
    if not vx: assert len(A) >= 2 and len(U) >= 2
    if complete(G, J):
        if A == J:
            if vx: return 'K3, A=J, vx', glue(G, B, v, Y, 'strong', x, strongs(G, v, Y, x))
            return 'K3, A=J', glue(G, B, v, Y, 'linked', x, [o[1:] for o in orders(G, Y | {v}, first=v, last=x)])
        big = A if len(A) == 2 else J - A
        out = []
        for p in U & big:
            y = next(iter(A - {p})); q = next(iter(J - A - {p})); out += pairtest(G, v, x, B, y, p, q)
        if out: return 'K3, pair test', out
        assert len(U) == 1 and vx; u = next(iter(U)); c, d = J - U
        if U == A:
            if len(B) == 3 and complete(G, B):
                a, b = B - {v}; return 'K3, chain', [[x, a, v, c, u, b, d]]
            return 'K3, change of cut', glue(G, {u, c, d}, u, B | {x}, 'plain', x, rooted(G, B | {x}, last=x))
        assert U == J - A
        return 'K3, U=J-A', glue(G, B, v, Y, 'strong', x, [[u, c, d, x], [u, d, c, x]])
    b = next(z for z in J if len(N(z) & J) == 2); a, c = J - {b}
    if len(A) == 1: return 'P3, |A|=1', glue(G, B, v, Y, 'plain', x, rooted(G, Y, last=x))
    if len(U) == 1:
        assert vx
        if len(B) == 3 and complete(G, B): return 'P3, |U|=1, paw', paw_lemma(G, B, v, J, x)
        return 'P3, |U|=1', greatest(G, rooted(G, B | {x}, first=x), J, v)
    if A == J:
        if vx:
            e = [[a, b, c], [c, b, a]]
            return 'P3, A=J, vx', glue(G, B, v, Y, 'strong', x, [o + [x] for o in e if o[-1] in U])
        if a not in U: a, c = c, a
        if b in U: return 'P3, A=J, b in U', pairtest(G, v, x, B, a, b, c)
        return 'P3, A=J, U=ac', greatest(G, prefix_xyB(G, x, a, B, v), {c, b}, v)
    if A == {a, c}:
        if c not in U: a, c = c, a
        return 'P3, A=ac', pairtest(G, v, x, B, a, c, b)
    if a not in A: a, c = c, a
    assert A == {a, b}
    if {a, c} <= U: return 'P3, A=ab, ac in U', pair(G, rooted(G, set(G) - {x, b}, last=c), b, x)
    if U == {b, c}:
        if not vx: return main_edge(G, b, x, 'P3, change of cut to b: ')
        return 'P3, U=bc, vx', pair(G, rooted(G, set(G) - {a, b}, first=x), b, a)
    assert U == {a, b}; Y2 = B | {a, x}
    if n >= 7 or not vx: return 'P3, U=ab', glue(G, {b, c}, b, Y2, 'plain', x, rooted(G, Y2, last=x))
    w = next(iter(B - {v})); out = []
    for o in orders(G, Y2 | {b}, first=w, last=x):
        i = o.index(b); out.append(o[:i+1] + [c] + o[i+1:] if o.index(v) < i else o[:i] + [c] + o[i:])
    return 'P3, U=ab, clique', out
def main_edge(G, v, x, pre=''):
    comps = [set(c) for c in nx.connected_components(G.subgraph(set(G) - {v}))]
    Y = next(c for c in comps if x in c); assert len(Y) == 2
    t, o = small_edge(G, v, x, Y, [c for c in comps if c != Y]); return pre + t, o
def admissible(G, x):
    V = set(G); 
    if not eligible(G, V, x) or G.degree(x) < 2: return False
    for a, b in nx.bridges(G):
        if G.degree(a) > 1 and G.degree(b) > 1: return False
    return True
def instance(G, x, v, stat, insts, fails):
    n = len(G); assert v != x
    Y = set(nx.node_connected_component(G.subgraph(set(G) - {v}), x)); J = Y - {x}; B = set(G) - Y
    assert J and len(B) >= 2 and sum(G.has_edge(v, y) for y in Y) >= 2
    Jc = conn(G, J)
    if not Jc and n >= 7: stat['(outside: J disconnected, n >= 7)'] += 1; return
    try:
        if len(Y) == 2: tag, res = main_edge(G, v, x)
        elif not Jc: tag, res = disconnected(G, v, x, Y, J, B)
        elif len(J) >= 4: tag, res = long_case(G, v, x, Y, J, B)
        elif len(J) == 2:
            if complete(G, Y) and not G.has_edge(v, x): tag, res = 'triangle Y, no vx', glue(G, B, v, Y, 'strong', x, [sorted(J) + [x]])
            elif complete(G, Y): tag, res = 'triangle Y, vx', glue(G, B, v, Y, 'strong', x, strongs(G, v, Y, x))
            else: tag, res = 'path Y', glue(G, B, v, Y, 'plain', x, rooted(G, Y, last=x))
        else: tag, res = J3(G, v, x, Y, J, B)
        assert res
        bad = [o for o in res if set(o) != set(G) or x not in (o[0], o[-1]) or not flex(G, o)]
        insts[(n, tag)] += 1; stat['orders n=%d' % n] += len(res)
        if bad: fails.append((n, tag, list(G.edges), 'x', x, 'v', v, bad[:2], len(bad), len(res)))
    except AssertionError as e:
        fails.append((n, 'ASSERT', e.args, list(G.edges), 'x', x, 'v', v))
def report(stat, insts, fails):
    for k in sorted(insts): print(k, insts[k])
    print(dict(stat)); print('instances', sum(insts.values()), 'failures', len(fails)); [print(f) for f in fails[:40]]
def run(nmax):
    stat = collections.Counter(); insts = collections.Counter(); fails = []
    for G in graph_atlas_g():
        n = G.number_of_nodes()
        if n < 5 or n > nmax or not nx.is_connected(G): continue
        cuts = list(nx.articulation_points(G)); LIM[0] = None if n <= 6 else 2
        for x in G:
            if not cuts or not admissible(G, x): continue
            for v in cuts: instance(G, x, v, stat, insts, fails)
    report(stat, insts, fails)
if __name__ == '__main__': run(int(sys.argv[1]) if len(sys.argv) > 1 else 7)
