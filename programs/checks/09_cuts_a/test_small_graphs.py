"""All graphs with 5 or 6 vertices, disconnected J and vx present: every top piece and every available relay for the
other pieces is stacked, glued to B, and the final order of G is tested by brute force."""
import networkx as nx
from networkx.generators.atlas import graph_atlas_g
from constructions import *
from procedure import glue_order
from test_lemmas import lower_relays
cnt = Counter(); tot = 0; none = []; badl = []
for g in graph_atlas_g():
    n = g.number_of_nodes()
    if n not in (5, 6) or not nx.is_connected(g): continue
    if any(g.degree(a) > 1 and g.degree(b) > 1 for a, b in nx.bridges(g)): continue
    cuts = set(nx.articulation_points(g))
    for x0 in g:
        if x0 in cuts or g.degree(x0) < 2: continue
        for v0 in cuts:
            if not g.has_edge(x0, v0): continue
            G = nx.relabel_nodes(g, {x0: 'x', v0: 'v'}); v, x = 'v', 'x'
            Y = next(set(c) for c in nx.connected_components(G.subgraph(set(G) - {v})) if x in c)
            P = [sorted(c) for c in nx.connected_components(G.subgraph(Y - {x}))]
            if len(P) < 2: continue
            tot += 1; G.adj_ = adj = {u: set(G[u]) for u in G}; B = set(G) - Y; found = 0
            for top in P:
                Rs = [None]
                for c in P:
                    if c is top: continue
                    L = lower_relays(c, adj)
                    Rs = [S if R is None else relay_compose(R, S, adj, v, x) for R in Rs for S in L.values()]
                for R in Rs:
                    Ts = []
                    if len(top) == 1: Ts.append(singleton_top(R, top[0], v, x, adj))
                    for mark in (1, 2):
                        try: o, F = find_order(v, top + [x], adj, 'D', mark, last=x)
                        except LookupError: continue
                        T = Double(o, F, adj, mark); Ts.append(stack(R, T, adj))
                    for T in Ts:
                        o = glue_order(G, B, v, T.order[1:]); ok = bool(fam('S', o, adj, budget=300000000))
                        cnt['n=%d' % n, ok] += 1; found += 1
                        if not ok: badl.append((sorted(map(str, G.edges())), o)); print('NOT FLEXIBLE', badl[-1])
            if not found: none.append(sorted((str(a), str(b)) for a, b in G.edges()))
print('instances', tot, 'final orders tested', dict(cnt), 'instances to which no stack applies', len(none))
for e in none: print('  no stack:', e)
