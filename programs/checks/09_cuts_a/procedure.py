"""The proof of the proposition on disconnected J carried out on every graph with 7 vertices.

For every (G, v, x) with n=7 satisfying the hypotheses the case distinction of the text is followed literally.
Smaller flexible orders are found by brute force (with the prescribed first or last vertex), the resulting
order of G is tested by brute force.   usage: python3 procedure.py [seed]
"""
import sys, networkx as nx
from networkx.generators.atlas import graph_atlas_g
from constructions import *
import constructions
seed = int(sys.argv[1]) if len(sys.argv) > 1 else 7
rng.seed(seed)

def conn(G, S): return nx.is_connected(G.subgraph(S))
def eligible(G, S, x): return conn(G, S) and conn(G, set(S) - {x}) and any(u != x and not G.has_edge(u, x) for u in S)
def induct(G, S, x, end='first'):
    """Induction hypothesis: flexible order of G[S] with x first (or last); at least 5 and fewer than n vertices."""
    S = set(S); assert 5 <= len(S) < len(G) and eligible(G, S, x), ('induction not applicable', S, x)
    o, _ = find_order(x, S - {x}, G.adj_)
    return o if end == 'first' else o[::-1]
def tree_from(G, S, l):
    H = G.subgraph(S); assert nx.is_tree(H) and H.degree(l) == 1 and len(S) in (3, 4)
    if len(S) == 3 or max(dict(H.degree).values()) == 2:
        o = list(nx.dfs_preorder_nodes(H, l))
    else:
        c = next(u for u in H if H.degree(u) == 3); r = [u for u in H if u not in (l, c)]; o = [l, c] + r
    assert fam('S', o, G.adj_); return o
def append(G, old, R, seq):
    """Hypotheses of lem:greatest; seq = order of h+R starting at h."""
    h = [u for u in old if set(G[u]) & set(R)][-1]
    assert seq[0] == h and set(seq[1:]) == set(R); return old + seq[1:]
def pair_i(G, old, a, b):
    ex = lambda u: G.has_edge(u, a) != G.has_edge(u, b)
    assert G.has_edge(a, b) and any(G.has_edge(u, a) and not G.has_edge(u, b) for u in old)
    assert ex([u for u in old if G.has_edge(u, a) or G.has_edge(u, b)][-1]); return old + [a, b]
def glue_order(G, B, v, Yorder):
    B = list(B); k = len(B); H = G.copy(); H.add_edge(v, 'ww'); H.adj_ = {u: set(H[u]) for u in H}
    if k == 3 and G.subgraph(B).number_of_edges() == 3: return [u for u in B if u != v] + [v] + Yorder
    if k <= 3: o = tree_from(H, B + ['ww'], 'ww')[::-1]
    else:
        assert 5 <= k + 1 < len(G) and eligible(H, B + ['ww'], 'ww'); o = find_order('ww', B, H.adj_)[0][::-1]
    return o[:-1] + Yorder

def lower(G, C, v, x):
    """Relay on the piece C, following the text."""
    adj = G.adj_; H = G.subgraph(C); k = len(C); cv = [u for u in C if G.has_edge(u, v)]
    e = H.number_of_edges(); complete = e == k * (k - 1) // 2
    if k == 1: o, F = find_order(None, C, adj); t = 'a'
    elif k == 3 and not complete:
        l = next(u for u in H if H.degree(u) == 1); o = list(nx.dfs_preorder_nodes(H, l)); F = fam('S', o, adj); t = 'a'
    elif k == 3 and len(cv) == 1:
        o = [v, cv[0]] + [u for u in C if u != cv[0]]; F = fam('S', o, adj, excl=((v, 1), (cv[0], 1))); o = o[1:]; t = 'b'
    elif complete and k >= 3: assert len(cv) >= 2; o, F = find_order(v, C, adj, 'D', last=cv[0]); o = o[1:]; t = 'c'
    elif k == 4 and e == 3 or k >= 5: o, F = find_order(None, C, adj); t = 'a'
    else: assert k == 4 and len(cv) == 4; o, F = find_order(v, C, adj, 'D'); o = o[1:]; t = 'c'
    return relay_single(o, t, F, adj, v, x)

def solve(G, v, x):
    adj = G.adj_; V = set(G); H = V - {x}
    comps = lambda S: [set(c) for c in nx.connected_components(G.subgraph(S))]
    Y = next(c for c in comps(V - {v}) if x in c); J = Y - {x}; B = V - Y; W = B - {v}
    P = comps(J); assert len(P) > 1; vx = G.has_edge(v, x)
    N = lambda u: set(G[u])
    def finish(T): return glue_order(G, B, v, T.order[1:]), T
    # large pieces
    for D in P:
        if len(D) < 4: continue
        if D - N(x):
            o = induct(G, D | {x}, x); K = H - D; h = [u for u in o if N(u) & K][-1]
            assert h in D and N(h) & K == {v}
            s = tree_from(G, K | {h}, h) if len(K) == 3 else induct(G, K | {h}, h)
            return 'large, misses x', append(G, o, K, s)
        if D - N(v):
            R = V - D
            if len(R) >= 5: return 'large, misses v', append(G, induct(G, R, x), D, induct(G, D | {v}, v))
            (w,) = W; (j,) = J - D
            if not vx: return 'large, misses v, path', append(G, [x, j, v, w], D, induct(G, D | {v}, v))
            o, F = find_order(v, D, adj); T = singleton_top(relay_single(o[1:], 'b', F, adj, v, x), j, v, x, adj)
            return 'large, misses v, stack', finish(T)[0]
    # cut vertices of H in small pieces
    for C in P:
        for a in C:
            if conn(G, H - {a}): continue
            assert len(C) <= 3
            D = next(c for c in comps(H - {a}) if v in c); K = H - D
            triangle = len(K) == 3 and G.subgraph(K).number_of_edges() == 3
            if len(D) == 3 and vx:
                (j,) = J - C; assert K == C
                if triangle: o = [v, a] + sorted(K - {a}); F = fam('S', o, adj, excl=((v, 1), (a, 1))); R = relay_single(o[1:], 'b', F, adj, v, x)
                else:
                    l = next(u for u in K if len(N(u) & K) == 1); o = list(nx.dfs_preorder_nodes(G.subgraph(K), l))
                    R = relay_single(o, 'a', fam('S', o, adj), adj, v, x)
                return 'cut in a piece, stack', finish(singleton_top(R, j, v, x, adj))[0]
            def xD():
                if len(D) >= 4: return induct(G, D | {x}, x)
                (j,) = J - C; (w,) = W; assert not vx; return [x, j, v, w]
            if not triangle:
                o = xD(); h = [u for u in o if N(u) & K][-1]; assert N(h) & K == {a}
                return 'cut in a piece, append', append(G, o, K, tree_from(G, K | {h}, h))
            assert K == C and N(v) & C == {a}
            s = (C - {a}) & N(x)
            if not s: return 'triangle, x sees a only', sorted(C - {a}) + [a] + xD()[::-1]
            if len(s) == 1:
                (b,) = s; (c,) = C - {a, b}
                return 'triangle, x sees one of b,c', pair_i(G, induct(G, H - {b}, c, 'last'), b, x)
    # crossing
    nc = lambda y: conn(G, H - {y})
    for y in J:
        if y in N(x) and nc(y) and (N(y) & H) - N(x):
            C = next(c for c in P if y in c); z = next(u for u in J - C if u in N(x) and nc(u))
            return 'crossing', pair_i(G, induct(G, H - {y}, z, 'last'), y, x)
    assert J <= N(x)
    if not vx:
        for C in P: assert len(C) == 3 and len(N(v) & C) == 1
        raise NotImplementedError     # needs n>=8
    # stacks
    twos = [c for c in P if len(c) == 2]; ones = [c for c in P if len(c) == 1]; res = []
    if twos:
        assert all(c <= N(v) for c in twos)
        o, F = find_order(v, twos[0] | {x}, adj, 'D', 2, last=x); T = Double(o, F, adj, 2); rest = [c for c in P if len(c) != 2]
        for c in twos[1:]: a, b = sorted(c); T = two_marks(T, a, b, adj)
        if rest:
            R = None
            for c in rest: S = lower(G, c, v, x); R = S if R is None else relay_compose(R, S, adj, v, x)
            T.mark = 1; T = stack(R, T, adj)
        return 'stack, edge on top', finish(T)[0]
    if ones: tops = [('stack, singleton on top', ones[0])]
    else: tops = [('stack, other top', c) for c in P]
    for tag, top in tops:
        R = None
        for c in P:
            if c is top: continue
            S = lower(G, c, v, x); R = S if R is None else relay_compose(R, S, adj, v, x)
        if ones: (j,) = top; T = singleton_top(R, j, v, x, adj)
        else:
            k = len(top); e = G.subgraph(top).number_of_edges()
            if e == k * (k - 1) // 2: o, F = find_order(v, top | {x}, adj, 'D', 1, last=x); T0 = Double(o, F, adj, 1)
            else: j = next(u for u in top if len(top) >= 5 or G.subgraph(top).degree(u) == 1); assert G.has_edge(j, v); o, F = find_order(None, top, adj, last=j); T0 = sweep(o, F, v, x, adj)
            T = stack(R, T0, adj)
        res.append((tag, finish(T)[0]))
    return res

if __name__ == '__main__':
    cnt = Counter(); bad = []; tot = 0
    for g in graph_atlas_g():
        if g.number_of_nodes() != 7 or not nx.is_connected(g): continue
        if any(g.degree(a) > 1 and g.degree(b) > 1 for a, b in nx.bridges(g)): continue
        cuts = set(nx.articulation_points(g))
        for x in g:
            if x in cuts or g.degree(x) < 2: continue
            for v in cuts:
                Y = next(C for C in nx.connected_components(g.subgraph(set(g) - {v})) if x in C)
                if nx.is_connected(g.subgraph(Y - {x})): continue
                G = g.copy(); G.adj_ = {u: set(G[u]) for u in G}; tot += 1
                try: r = solve(G, v, x)
                except (AssertionError, LookupError, StopIteration, RuntimeError, NotImplementedError) as err:
                    bad.append((sorted(g.edges()), 'v', v, 'x', x, repr(err)[:300])); print('FAILED', bad[-1]); continue
                for tag, o in (r if isinstance(r, list) else [r]):
                    assert x in (o[0], o[-1]) and sorted(o) == sorted(G)
                    try: ok = 'flexible' if fam('S', o, G.adj_, budget=300000000) else 'NOT FLEXIBLE'
                    except RuntimeError: ok = 'undecided'
                    cnt[tag, ok] += 1
                    if ok != 'flexible': print(ok, sorted(g.edges()), 'v', v, 'x', x, 'order', o, tag)
                sys.stdout.flush()
    print('instances (G,v,x):', tot, ' failures of the construction:', len(bad))
    for k in sorted(cnt): print(k, cnt[k])
