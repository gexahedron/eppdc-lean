"""Exhaustive small tests of the lemmas on relays, stacks and sweeps (all contact sets, v,Y with |Y|<=6)."""
import itertools, sys, networkx as nx
from networkx.generators.atlas import graph_atlas_g
from constructions import *
v, x = 'v', 'x'
small = [g for g in graph_atlas_g() if 1 <= g.number_of_nodes() <= 4 and nx.is_connected(g)]
def name(g):
    n, m = g.number_of_nodes(), g.number_of_edges()
    if n == 4: return {3: 'tree', 4: 'square' if max(dict(g.degree).values()) == 2 else 'paw', 5: 'diamond', 6: 'K4'}[m]
    return {(1,0): 'K1', (2,1): 'K2', (3,2): 'P3', (3,3): 'K3'}[n, m]
def subsets(L): return [set(c) for k in range(1, len(L) + 1) for c in itertools.combinations(L, k)]
def build(parts, vx=True):
    """parts: list of (graph, contacts at v, contacts at x), vertices prefixed by the index of the part."""
    adj = {v: set(), x: set()}
    def add(a, b): adj.setdefault(a, set()).add(b); adj.setdefault(b, set()).add(a)
    if vx: add(v, x)
    Ds = []
    for k, (g, cv, cx) in enumerate(parts):
        f = lambda u: '%s%d' % ('abcdefg'[k], u)
        for u in g: adj.setdefault(f(u), set())
        for a, b in g.edges(): add(f(a), f(b))
        for u in cv: add(f(u), v)
        for u in cx: add(f(u), x)
        Ds.append([f(u) for u in g])
    return adj, Ds
def lower_relays(D, adj, check=True):
    """All relays available for D by the four constructions (one local order each)."""
    out = {}
    try: o, F = find_order(None, D, adj); out['a'] = relay_single(o, 'a', F, adj, v, x, check)
    except LookupError: pass
    try: o, F = find_order(v, D, adj); out['b'] = relay_single(o[1:], 'b', F, adj, v, x, check)
    except LookupError: pass
    try: o, F = find_order(v, D, adj, 'D'); out['c'] = relay_single(o[1:], 'c', F, adj, v, x, check)
    except LookupError: pass
    cv = [u for u in D if v in adj[u]]
    if len(D) == 3 and all(len(adj[u] & set(D)) == 2 for u in D) and len(cv) == 1:
        o = [v, cv[0]] + [u for u in D if u != cv[0]]
        F = fam('S', o, adj, excl=((v, 1), (cv[0], 1)))
        assert F; out["b'"] = relay_single(o[1:], 'b', F, adj, v, x, check)
    return out
if __name__ == '__main__':
    cnt = Counter()
    # 1. relays of one piece, all contact sets
    rel = []
    for g in small:
        for cv in subsets(list(g)):
            for cx in subsets(list(g)):
                adj, (D,) = build([(g, cv, cx)])
                R = lower_relays(D, adj)
                for k in R: cnt['relay ' + k] += 1
                if not R: cnt['no relay: ' + name(g)] += 1
                rel.append((g, cv, cx))
    print(dict(cnt)); sys.stdout.flush()
    # 2. compositions of two relays, |K|<=4 ; 3. singleton on top
    cnt = Counter()
    for p, q in itertools.product(rel, repeat=2):
        if p[0].number_of_nodes() + q[0].number_of_nodes() > 4: continue
        adj, (D1, D2) = build([p, q])
        for k1, R1 in lower_relays(D1, adj, False).items():
            for k2, R2 in lower_relays(D2, adj, False).items():
                relay_compose(R1, R2, adj, v, x); cnt['compose %s%s' % (k1, k2)] += 1
    print(dict(cnt)); sys.stdout.flush(); cnt = Counter()
    for p in rel:
        if p[0].number_of_nodes() > 3 and (len(p[1]) + len(p[2])) % 3: continue
        adj, (D, J) = build([p, (nx.empty_graph(1), {0}, {0})])
        for k, R in lower_relays(D, adj, False).items():
            singleton_top(R, J[0], v, x, adj); cnt['singleton on top of %s, %s' % (name(p[0]), k)] += 1
    print(dict(cnt)); sys.stdout.flush(); cnt = Counter()
    # 4. sweeps: all J with <=4 vertices, all contact sets
    for g in small:
        if g.number_of_nodes() < 2: continue
        V = list(g); special = name(g) in ('square', 'paw', 'diamond')
        for cv in subsets(V):
            for cx in subsets(V):
                if len(cv) < 2 or len(cx) < 2 or not cv & cx: continue
                adj, (J,) = build([(g, cv, cx)])
                if special:
                    if len(cv) < 4 or len(cx) < 4: continue
                    E, ex = {'square': ('01 12 23 03', (0,-1,1,-1)), 'paw': ('02 12 13 23', (0,-1,3,-1)),
                             'diamond': ('01 02 12 13 23', (1,-1,2,-1))}[name(g)]
                    h = nx.Graph([(int(e[0]), int(e[1])) for e in E.split()])
                    adj, (J,) = build([(h, {0,1,2,3}, {0,1,2,3})]); J.sort()
                    F = fam('S', J, adj, excl=((J[ex[0]], ex[1]), (J[ex[2]], ex[3]))); assert F
                    sweep(J, F, v, x, adj); cnt['sweep ' + name(g)] += 1; continue
                for j in sorted(cv & cx):
                    try: o, F = find_order(None, J, adj, last='a%d' % j)
                    except LookupError: cnt['no flexible order ending at j: ' + name(g)] += 1; continue
                    sweep(o, F, v, x, adj); cnt['sweep ' + name(g)] += 1
    print(dict(cnt)); sys.stdout.flush(); cnt = Counter()
    # 5. stack on strong doubles with a mark; two marks
    for top in small:
        if top.number_of_nodes() > 3: continue
        for cv in subsets(list(top)):
            for cx in subsets(list(top)):
                for low in rel:
                    if top.number_of_nodes() + low[0].number_of_nodes() > 4: continue
                    adj, (D, P) = build([low, (top, cv, cx)])
                    try: o, F = find_order(v, P + [x], adj, 'D', 1, last=x)
                    except LookupError: cnt['no marked double: ' + name(top)] += 1; continue
                    T = Double(o, F, adj, 1)
                    for k, R in lower_relays(D, adj, False).items(): stack(R, T, adj); cnt['stack %s under %s' % (k, name(top))] += 1
    K2 = nx.complete_graph(2); full = (K2, {0, 1}, {0, 1})
    adj, (D, P) = build([full, full]); o, F = find_order(v, P + [x], adj, 'D', 2, last=x)
    T = two_marks(Double(o, F, adj, 2), D[0], D[1], adj); cnt['two marks'] += 1
    adj, (S, D, P) = build([(nx.empty_graph(1), {0}, {0}), full, full]); o, F = find_order(v, P + [x], adj, 'D', 2, last=x)
    T = two_marks(Double(o, F, adj, 2), D[0], D[1], adj); T.mark = 1
    stack(lower_relays(S, adj)['a'], T, adj); cnt['singleton under two edges'] += 1
    print(dict(cnt))
