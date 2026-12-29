"""(1) lemma cuts:expose on random flexible families; (2) stacks with a top piece of order 3 or 4 over a lower piece
of order 3 (|Y|=7, 8): all words validated, flexibility tested on random exterior matchings; (3) samples with n=8
from the cases 'large pieces', final order tested by brute force."""
import sys, itertools, time, networkx as nx
from constructions import *
import constructions as C, procedure as P
from test_lemmas import build, small, name, subsets
def allm(ports):
    if not ports: yield {}; return
    p = ports[0]
    for q in ports[1:]:
        for m in allm([u for u in ports[1:] if u != q]): m = dict(m); m[p] = q; m[q] = p; yield m
def as_words(m):
    pairs = {frozenset(e) for e in m.items()}; return {p: (p, k) for k, e in enumerate(pairs) for p in e}
def expose_test(trials):
    ports = list(range(6)); A = list(allm(ports)); n = 0
    while n < trials:
        F = rng.sample(A, rng.randint(3, 6))
        if not flexible([as_words(m) for m in F]): continue
        n += 1; out = []
        for m in F:
            g = rng.choice(ports); d = m[g]
            for c, e in ((g, d), (d, g)):
                k = {p: q for p, q in m.items() if p not in (g, d)}; k.update({c: 'p', 'p': c, e: 'q', 'q': e}); out.append(as_words(k))
        assert flexible(out)
    print('expose: %d random flexible families on 6 ports, distinguished pairs arbitrary: all pass' % n)
def random_flexible(members, trials=3000):
    ports = list(members[0]); ms = [matching(S) for S in members]
    for _ in range(trials):
        p = ports[:]; rng.shuffle(p); M = {}
        for a, b in zip(p[::2], p[1::2]): M[a] = b; M[b] = a
        for A in ms:
            q = p[0]; c = 0
            while True:
                q = M[A[q]]; c += 2
                if q == p[0]: break
            if c == len(p): break
        else: return False
    return True
if __name__ == '__main__':
    expose_test(300)
    cnt = Counter(); v, x = 'v', 'x'
    for top in small:
        if top.number_of_nodes() < 3: continue
        V = list(top)
        for cv in subsets(V):
            nt = name(top)
            if nt == 'P3' and not {u for u in top if top.degree(u) == 1} <= cv: continue
            if len(V) == 4 and len(cv) < 4: continue
            for low, lv in [(nx.path_graph(3), {0, 2}), (nx.path_graph(3), {0, 1, 2}), (nx.complete_graph(3), {0}), (nx.complete_graph(3), {0, 1, 2}), (nx.complete_graph(3), {0, 1})]:
                adj, (D, J) = build([(low, lv, set(low)), (top, cv, set(V))])
                G = nx.Graph([(a, b) for a in adj for b in adj[a]]); G.adj_ = adj
                R = P.lower(G, D, v, x)
                if nt in ('K3', 'K4'): o, F = find_order(v, J + [x], adj, 'D', 1, last=x); T = Double(o, F, adj, 1)
                elif nt in ('square', 'paw', 'diamond'):
                    H = G.subgraph(J)
                    E, ex = {'square': ('01 12 23 03', (0,-1,1,-1)), 'paw': ('02 12 13 23', (0,-1,3,-1)), 'diamond': ('01 02 12 13 23', (1,-1,2,-1))}[nt]
                    J = next(list(p) for p in itertools.permutations(J) if all(H.has_edge(p[a], p[b]) == (('%d%d' % (a, b)) in E.split()) for a in range(4) for b in range(a + 1, 4)))
                    F = fam('S', J, adj, excl=((J[ex[0]], ex[1]), (J[ex[2]], ex[3]))); T = sweep(J, F, v, x, adj)
                else:
                    j = next(u for u in J if len(adj[u] & set(J)) == 1); o, F = find_order(None, J, adj, last=j); T = sweep(o, F, v, x, adj)
                assert T.mark == 1
                S = stack(R, T, adj, check=False); assert random_flexible(S.members); cnt['%s under %s' % (name(low), nt)] += 1
    print('stacks:', dict(cnt)); sys.stdout.flush()
    cnt = Counter(); inst = []
    for D in small:
        if D.number_of_nodes() != 4: continue
        for cv in subsets(list(D)):
            for cx in subsets(list(D)):
                if len(cv) == 4 and len(cx) == 4: continue
                for vx in (0, 1): inst.append((D, cv, cx, vx))
    rng.shuffle(inst)
    t0 = time.time()
    for D, cv, cx, vx in inst:
        if time.time() - t0 > 240: break
        G = nx.Graph(D.edges()); G.add_edges_from([('v', 'w'), ('v', 'j'), ('j', 'x')] + [('v', u) for u in cv] + [('x', u) for u in cx])
        if vx: G.add_edge('v', 'x')
        if any(G.degree(a) > 1 and G.degree(b) > 1 for a, b in nx.bridges(G)): continue
        G.adj_ = {u: set(G[u]) for u in G}
        tag, o = P.solve(G, 'v', 'x')
        try: ok = bool(fam('S', o, G.adj_, budget=40000000))
        except RuntimeError: ok = 'undecided'
        cnt[tag, ok] += 1
        if ok is False: print('NOT FLEXIBLE', G.edges(), o, tag)
    for k in sorted(cnt, key=str): print('n=8', k, cnt[k])
