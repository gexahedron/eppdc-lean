"""Two triangles joined by a bridge, and the chain of three triangles: tables, systems, and the
written case distinctions, tested against every exterior matching."""
import os, sys, re
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
from eppdc_check import *
TEX = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../parts/10_finite_a.tex')).read()
# names of the starts: a-,a+,g-,g+,b-,b+ (alpha, gamma, beta) and z (zeta)
COLS = ['a+', 'g-', 'g+', 'b-', 'z']
ROWS = {  # name: (departure, words for COLS, pairs)
 'A0': ('a+', ['abg','ga','gb','bag','g'], 'a-g- b+g+ b-z'),
 'A1': ('a+', ['abg','g','gb','bag','ga'], 'a-z b+g+ g-b-'),
 'A2': ('a+', ['abg','ga','g','bag','gb'], 'a-g- b+z g+b-'),
 'A3': ('a+', ['abg','g','g','bga','gab'], 'a-b- b+z g-g+'),
 'B0': ('g+', ['abg','ga','g','bag','gb'], 'a-g- b+z a+b-'),
 'B1': ('g+', ['abg','g','g','bga','gab'], 'a-b- b+z a+g-'),
 'B2': ('g+', ['agb','g','g','bag','gba'], 'a-z b+a+ g-b-'),
 'V0': ('b-', ['abg','ga','gb','bag','g'], 'b+g+ a-g- a+z'),
 'V1': ('b-', ['abg','ga','g','bag','gb'], 'b+z a-g- g+a+'),
 'V2': ('b-', ['abg','g','gb','bag','ga'], 'b+g+ a-z g-a+'),
 'V3': ('b-', ['agb','g','g','bag','gba'], 'b+a+ a-z g+g-')}
def pp(t):
    ps = re.findall(r'(z|[abg][+-])', t); return frozenset(frozenset(ps[i:i+2]) for i in (0, 2, 4))
rank = {'a': 0, 'g': 1, 'b': 2}
G = {'a': r'\alpha', 'b': r'\beta', 'g': r'\gamma'}
def texrow(name):
    d, w, p = ROWS[name]
    nm = lambda s: r'\zeta' if s == 'z' else G[s[0]] + '^' + s[1]
    pairs = re.findall(r'(z|[abg][+-])', p)
    return ('$\\mathrm %s_%s$&$%s$&' % (name[0], name[1], nm(d)) + '&'.join('$' + ''.join(G[c] for c in x) + '$' for x in w)
        + '&$' + r',\ '.join(nm(pairs[i]) + nm(pairs[i+1]) for i in (0, 2, 4)) + r'$\\')
if '--print' in sys.argv:
    for n in ROWS: print(texrow(n))
    sys.exit()
bad = 0
for n, (d, w, p) in ROWS.items():
    W = dict(zip(COLS, w)); W['a-'] = 'a'; W['b+'] = 'b'
    use = {}
    for s, x in W.items():
        assert len(set(x)) == len(x)
        if s != 'z':
            assert x[0] == s[0] and all((rank[c] > rank[s[0]]) == (s[1] == '+') for c in x[1:]), (n, s, x)
        else: assert x[0] == 'g'
        for e in zip(x, x[1:]): use[frozenset(e)] = use.get(frozenset(e), 0) + 1
    assert len(use) == 3 and set(use.values()) == {2}, (n, use)
    assert W[d][-1] == 'g'
    ends = {}
    for s, x in W.items():
        if s != d: ends.setdefault(x[-1], []).append(s)
    assert frozenset(frozenset(v) for v in ends.values()) == pp(p) and len(ends) == 3, n
    assert texrow(n) in TEX, ('row not in tex', n)
def dm(P): return {a: b for q in P for a, b in (tuple(q), tuple(q)[::-1])}
for F, ports in (('A', 'a- g- g+ b- b+ z'), ('B', 'a- a+ g- b- b+ z'), ('V', 'a- a+ g- g+ b+ z')):
    fam = [dm(pp(ROWS[r][2])) for r in ROWS if r[0] == F]
    fails = [m for m in all_matchings(ports.split()) if not any(closes(A, m) for A in fam)]
    print('family', F, 'unanswered matchings:', [' '.join(sorted(''.join(sorted(q)) for q in map(set, {frozenset(i) for i in m.items()}))) for m in fails])
    assert len(fails) == (1 if F == 'B' else 0)
print('table rows: OK')
# ---- barbell: order a,c,e,d,b,f = 0..5 ; left (alpha,gamma,beta)=(a,c,b), right (f,d,e) reversed
E = norm_edges([(0,1),(1,4),(0,4),(2,3),(3,5),(2,5),(1,3)])
Lm = {'a': 0, 'g': 1, 'b': 4}; Rm = {'a': 5, 'g': 3, 'b': 2}
def lstart(s): return (Lm[s[0]], 1 if s[1] == '+' else -1)
def rstart(s): return (Rm[s[0]], -1 if s[1] == '+' else 1)
def words(row):
    d, w, _ = ROWS[row]; W = dict(zip(COLS, w)); W['a-'] = 'a'; W['b+'] = 'b'; return d, W
def barbell(l, r):
    dl, WL = words(l); dr, WR = words(r)
    S = {lstart(s): tuple(Lm[c] for c in x) for s, x in WL.items() if s != 'z'}
    S.update({rstart(s): tuple(Rm[c] for c in x) for s, x in WR.items() if s != 'z'})
    S[lstart(dl)] += tuple(Rm[c] for c in WR['z']); S[rstart(dr)] += tuple(Lm[c] for c in WL['z'])
    return S
A = ['A0','A1','A2','A3']; B = ['B0','B1','B2']; V = ['V0','V1','V2','V3']
def fam(ls, rs):
    out = []
    for l in ls:
        for r in rs:
            S = barbell(l, r); assert not system_errors(6, E, S), (l, r, system_errors(6, E, S)); out.append(terminal_matching(S))
    return out
F = {'AA': fam(A, A), 'V': fam(V, ['A0','A2']), 'Bl': fam(B, A), 'Br': fam(['A0','A1'], B)}
ls, rs = lstart, rstart
SL = {ls(s) for s in ['a-','g-','g+','b-','b+']} | {rs('a+')}
used = {}
for M in all_matchings(starts(6)):
    cross = any((p in SL) != (q in SL) for p, q in M.items())
    if cross: k = 'AA'
    elif M[rs('a-')] != rs('g-'): k = 'V'
    elif not (M[ls('b+')] == rs('a+') and M[ls('b-')] == ls('g-') and M[ls('a-')] == ls('g+')): k = 'Bl'
    else: k = 'Br'
    assert any(closes(X, M) for X in F[k]), (k, M)
    used[k] = used.get(k, 0) + 1
print('barbell: written case distinction answers all matchings', used)
print('barbell order flexible (exhaustive):', order_flexible(6, E))
# ---- chain: order x,a,v,c,u,b,d = 0..6
E7 = norm_edges([(1,2),(2,5),(1,5),(0,2),(0,4),(2,4),(3,4),(4,6),(3,6)])
x,a,v,c,u,b,d = range(7)
up = {0: a, 1: v, 2: c, 3: u, 4: b, 5: d}   # barbell vertex -> chain vertex
def lift(S):
    T = {(up[p], s): tuple(up[i] for i in w) for (p, s), w in S.items()}
    ou, ov = T[(u,-1)], T[(v,-1)]
    T[(x,-1)] = (x,); T[(v,-1)] = (v, x); T[(x,1)] = (x,) + ou; T[(u,-1)] = (u, x) + ov
    return T
one = []
for ls_, rs_ in ((A, A), (V, ['A0','A2']), (B, A), (['A0','A1'], B)):
    for l in ls_:
        for r in rs_:
            T = lift(barbell(l, r)); assert not system_errors(7, E7, T); one.append(terminal_matching(T))
CL = {'a': a, 'g': v, 'b': b}; CR = {'a': d, 'g': u, 'b': c}
def chain(l, r):
    dl, WL = words(l); _, WR = words(r); S = {}
    for s, w in WL.items():
        if s != 'z': S[(CL[s[0]], 1 if s[1] == '+' else -1)] = tuple(CL[i] for i in w)
    for s, w in WR.items():
        if s not in ('z', 'g+'): S[(CR[s[0]], -1 if s[1] == '+' else 1)] = tuple(CR[i] for i in w)
    S[(x,-1)] = (x,); S[(u,-1)] = (u, x)
    S[(d,-1)] += (x,) + tuple(CL[i] for i in WL['z'])
    S[(x,1)] = (x, v) + tuple(CR[i] for i in WR['z'])
    S[(CL[dl[0]], 1 if dl[1] == '+' else -1)] += tuple(CR[i] for i in WR['g+'])
    return S
two = {}
for nm, Ls in (('A', A), ('V', V)):
    two[nm] = []
    for l in Ls:
        for r in A:
            S = chain(l, r); assert not system_errors(7, E7, S), (l, r, S, system_errors(7, E7, S)); two[nm].append(terminal_matching(S))
SL = {(a,-1),(v,-1),(v,1),(b,-1),(b,1),(d,-1)}
cnt = {}
for M in all_matchings(starts(7)):
    if M[(x,-1)] != (v,-1): k = 'first'; fm = one
    else:
        N = dict(M); p, q = M[(u,-1)], (v,-1)   # contract x^-u^-: induced matching
        N[p], N[q] = q, p; del N[(x,-1)], N[(u,-1)]
        k = 'A' if any((s in SL) != (t in SL) for s, t in N.items()) else 'V'; fm = two[k]
    assert any(closes(X, M) for X in fm), (k, M)
    cnt[k] = cnt.get(k, 0) + 1
print('chain: written case distinction answers all matchings', cnt)
