"""The case |J| = 5 of the text (some y in U is no cut vertex of J), which needs n >= 8: random graphs with
x,y,v,w = 0,1,2,3 and T = J - y = {4,..,7}, x complete to J, in the order x,y,v,w,T for an order of T for which v,T is
flexible.  The systems are built explicitly as in lem:greatest (F-words on the edges between {x,y} and T, a system on
x,y,v,w, a system on v,T, link at v), checked to be systems, and all 15!! exterior matchings are tested against them.
Run: nice -n 19 python3 check_append8.py [number of graphs]"""
import sys, os, itertools, random
import numpy as np
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import eppdc_check as E
random.seed(3)
def fwords(n, F):
    W = {s: (s[0],) for s in E.starts(n)}; at = {s: s for s in E.starts(n)}      # at[slot] = start whose word is there
    for d in range(n - 1, 0, -1):
        for i in range(n - d):
            if frozenset((i, i + d)) in F:
                a, b = at[(i, 1)], at[(i + d, -1)]; W[a] += (i + d,); W[b] += (i,); at[(i + d, -1)] = a; at[(i, 1)] = b
    return W, {a: sl for sl, a in at.items()}
def family(n, edges, h):
    """all systems obtained by appending the vertices > cut after 0..k-1; h = greatest old neighbour, k = h + 2"""
    k = h + 2; ed = E.norm_edges(edges); new = list(range(k, n))
    D = [e for e in ed if max(e) < k]; R = {frozenset(h if z == h else z for z in e) for e in ed if min(e) == h and max(e) >= k} | {e for e in ed if min(e) >= k}
    F = {e for e in ed if min(e) < k <= max(e)} - {e for e in ed if min(e) == h}; assert all(min(e) <= h for e in F)
    lab = [h] + new; loc = {v: i for i, v in enumerate(lab)}
    S1 = list(E.all_systems(k, [tuple(e) for e in D])); S2 = {}
    for s in E.all_systems(len(lab), [tuple(loc[z] for z in e) for e in R]): S2.setdefault(E._key(E.terminal_matching(s)), s)
    S1 = list({E._key(E.terminal_matching(s)): s for s in S1}.values()); W, pi = fwords(n, F)
    assert E.family_flexible([E.terminal_matching(s) for s in S1])[0] and E.family_flexible([E.terminal_matching(s) for s in S2.values()])[0]
    for a in S1:
        for b in S2.values():
            b2 = {(lab[v], q): tuple(lab[z] for z in w) for (v, q), w in b.items()}
            L = {s: w for s, w in a.items() if s != (h, 1)}; L.update({s: w for s, w in b2.items() if s != (h, -1)})
            m = next(s for s, w in b2.items() if w[-1] == h and s != (h, -1)); L[m] = b2[m] + a[(h, 1)][1:]
            yield {s: W[s] + L[pi[s]][1:] for s in L}
def allm(p):
    if not p: return np.zeros((1, 16), dtype=np.int8)
    out = []
    for i in range(1, len(p)):
        r = allm(p[1:i] + p[i+1:]).copy(); r[:, p[0]] = p[i]; r[:, p[i]] = p[0]; out.append(r)
    return np.concatenate(out)
n = 8; sts = E.starts(n); num = {s: i for i, s in enumerate(sts)}; ALL = allm(list(range(16))); np.random.seed(1); done = bad = 0
while done < (int(sys.argv[1]) if len(sys.argv) > 1 else 12):
    q = random.choice([.5, .7, .9]); T = [e for e in itertools.combinations(range(4, 8), 2) if random.random() < q]
    vT = [(2, t) for t in range(4, 8) if random.random() < .5]; yT = [(1, t) for t in range(4, 8) if random.random() < .6]
    if not vT or len(vT) == 4 or not yT: continue
    loc = [(0 if a == 2 else a - 3, b - 3) for a, b in vT + T]; con = {4}
    for _ in range(4): con |= {z for e in T if set(e) & con for z in e}
    if len(con) < 4: continue
    sy = {E._key(A): A for A in map(E.terminal_matching, E.all_systems(5, loc))}
    if not sy or not E.family_flexible(list(sy.values()))[0]: continue
    edges = [(0, 1), (1, 2), (2, 3)] + [(0, t) for t in range(4, 8)] + vT + yT + T; mats = []
    for s in family(n, edges, 2):
        if len(mats) < 200: assert not E.system_errors(n, edges, s), E.system_errors(n, edges, s)
        A = E.terminal_matching(s); mats.append([num[A[t]] for t in sts])
    mats = np.unique(np.array(mats, dtype=np.int8), axis=0); np.random.shuffle(mats); un = ALL
    for A in mats:
        p = np.zeros(len(un), dtype=np.int64); ok = np.ones(len(un), dtype=bool); ix = np.arange(len(un))
        for _ in range(n - 1): p = un[ix, A[p]].astype(np.int64); ok &= p != 0
        un = un[~ok]
        if not len(un): break
    done += 1; bad += len(un) > 0; print(len(edges), 'edges,', len(mats), 'matchings, unanswered', len(un), edges if len(un) else '', flush=True)
print('graphs', done, 'failures', bad)
