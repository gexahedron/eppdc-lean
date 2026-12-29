"""Order five: explicit families, exhaustive answers, exhaustive flexibility, completeness of the case list."""
import os, sys
from itertools import permutations, combinations, product
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
from eppdc_check import *
TEX = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../parts/10_finite_a.tex')).read()
def ed(s): return norm_edges([(int(e[0]), int(e[1])) for e in s.split()])
def mk(E, **w):
    S = {}
    for k, t in w.items():
        if len(t) > 1: assert t in TEX, ('word not in tex', t)
        S[(int(k[1]), -1 if k[0] == 'L' else 1)] = tuple(map(int, t))
    e = system_errors(5, E, S); assert not e, (w, e); return S
L = lambda i: (i, -1); R = lambda i: (i, 1)
def answered(fam, Ms, name):
    mats = [terminal_matching(S) for S in fam]; n = 0
    for M in Ms:
        n += 1; assert any(closes(A, M) for A in mats), (name, M)
    print('  %-34s %3d systems answer all %3d matchings' % (name, len(fam), n))
ALL = list(all_matchings(starts(5)))
# --- K_{2,3} and K_{2,3}+12
E0 = ed('01 02 04 13 23 34'); E1 = E0 | ed('12')
last = (('234', '3'), ('23', '34'))
f = []
for r2, r3 in last:
    for stop1 in 'RL':
        for stop3 in (0, 1):
            w = {'R1': '1', 'L4': '401', 'R0': '043'}
            mov = 'L4' if stop1 == 'R' else 'R1'; w[mov] += '3'
            w[(mov, 'R0')[stop3]] += '2'
            f.append(mk(E0, L0='0', R4='4', L1='1', L2='20', L3='3102', R2=r2, R3=r3, **w))
answered(f, [M for M in ALL if M[L(0)] != L(2)], 'K23, L0L2 not in M')
f = []
for r2, r3 in last:
    for p in permutations((1, 2, 3)):
        if p[0] == 3: continue
        ext = {1: '', 2: '2', 3: '23'}
        f.append(mk(E1, L0='0', R4='4', L1='1', L2='20', L3='3102', R2=r2, R3=r3,
                    R0='0431' + ext[p[0]], R1='1' + ext[p[1]], L4='401' + ext[p[2]]))
answered(f, [M for M in ALL if M[L(0)] != L(2)], 'K23+12, L0L2 not in M')
f = [mk(E0, L0='0', R4='4', L1='1', L2='201', L3=a[0], L4=a[1], R0=b[0], R1=b[1], R2=c[0], R3=c[1])
     for a in (('310', '402'), ('3102', '40')) for b in (('0432', '13'), ('043', '132')) for c in last]
answered(f, [M for M in ALL if M[L(0)] == L(2)], 'K23, L0L2 in M')
f = []
for p in permutations((2, 3, 4)):
    if p[2] == 4: continue
    ext = {2: '', 3: '3', 4: '34'}
    f.append(mk(E1, L0='0', R4='4', L1='1', L2='201', L3='310', R0='04312', R3='3',
                R1='12' + ext[p[0]], R2='2' + ext[p[1]], L4='402' + ext[p[2]]))
answered(f, [M for M in ALL if M[L(0)] == L(2) and M[L(1)] != L(3)], 'K23+12, L0L2 in, L1L3 not in M')
f = [mk(E1, L0='0', R4='4', L1='10', L2='2', L3='3201', L4='40213', R0='0431', R1=a, R2=b, R3=c)
     for a, b, c in (('12', '234', '3'), ('1234', '2', '3'), ('12', '23', '34'), ('123', '2', '34'))]
answered(f, [M for M in ALL if M[L(0)] == L(2) and M[L(1)] == L(3)], 'K23+12, L0L2 and L1L3 in M')
# --- diamond with both low vertices in X ; order p,a,b,q,x
D0 = ed('01 02 12 13 23 04 34'); D1 = D0 | ed('24')
low = (('10', '21'), ('1', '210'))
T = ['0431 12 4023', '0432 1 40213', '0432 13 4021', '0431 123 402']
f = [mk(D0, L0='0', R4='4', L1=l[0], L2=l[1], L3='3102', R2=r[0], R3=r[1], R0=t.split()[0], R1=t.split()[1], L4=t.split()[2])
     for l in low for r in last for t in T]
answered(f, ALL, 'diamond, 24 absent')
LEFT = ['04231 12 243 3102 34 4023', '04321 1342 24 3102 3 4023', '04231 123 243 3102 34 402', '04231 1243 234 3102 3 402']
RIGHT = ['042 123 243 3102 34 40231', '0432 1243 24 3102 3 40231', '042 132 243 3201 34 40213', '0432 1342 24 3201 3 40213']
fam = {}
for i, l in enumerate(low):
    for j, tab in enumerate((LEFT, RIGHT)):
        fam[i, j] = [mk(D1, L0='0', R4='4', L1=l[0], L2=l[1], **dict(zip(('R0', 'R1', 'R2', 'L3', 'R3', 'L4'), t.split()))) for t in tab]
cnt = {}
for M in ALL:
    i = 0 if M[L(0)] != L(1) else 1           # partner of L0 at 0 is L1 (i=0) or L2 (i=1)
    partner, rest = (L(1), L(2)) if i == 0 else (L(2), L(1))
    N = dict(M); p, q = M[L(0)], M[partner]; N[p], N[q] = q, p
    j = 1 if N[rest] == R(0) else 0
    assert any(closes(terminal_matching(S), M) for S in fam[i, j]), M
    cnt[i, j] = cnt.get((i, j), 0) + 1
print('  diamond, 24 present: written choice answers all', len(ALL), 'matchings', cnt)
for t in T: assert '&'.join(r'\txt{%s}' % w for w in t.split()) in TEX, t
for a, b in zip(LEFT, RIGHT):
    for t in (a, b): assert '&'.join(r'\txt{%s}' % w for w in t.split()) in TEX, t
for n, E in (('K23', E0), ('K23+12', E1), ('diamond', D0), ('diamond+24', D1)):
    print('  order', n, 'flexible (exhaustive):', order_flexible(5, E)[0])
# --- completeness: root = 0
V = range(5); allE = list(combinations(V, 2))
def conn(E, S):
    S = set(S); seen = {min(S)}; st = [min(S)]
    while st:
        v = st.pop()
        for w in S - seen:
            if frozenset((v, w)) in E: seen.add(w); st.append(w)
    return seen == S
def canon(E, fix0):
    best = None
    for p in permutations(V):
        if fix0 and p[0] != 0: continue
        k = tuple(sorted(tuple(sorted(p[v] for v in e)) for e in E)); best = k if best is None or k < best else best
    return best
pairs = {}; graphs = set()
for m in range(1 << 10):
    E = {frozenset(allE[i]) for i in range(10) if m >> i & 1}
    if conn(E, V) and all(conn(E, set(V) - {v}) for v in V):
        graphs.add(canon(E, False))
        if sum(0 in e for e in E) < 4: pairs[canon(E, True)] = E
print('2-connected graphs of order five:', len(graphs), '; pairs (G,x) with x eligible:', len(pairs))
def induced(E, a, b, c): return frozenset((a, b)) in E and frozenset((b, c)) in E and frozenset((a, c)) not in E
def paths(E, o): return induced(E, *o[:3]) and induced(E, *o[2:])
tab = {}   # rows of the table in the text: (H, X, treatment)
H = {'path': '12 23 34', 'star': '31 32 34', 'paw': '12 13 23 14', 'square': '12 23 34 14', 'diamond': '12 13 23 24 34', 'K4': '12 13 14 23 24 34'}
# diamond: 1,4 low (p,q), 2,3 high (a,b).  paw: 1=a,2=b,3=c,4=d.  star: centre 3.
ROWS = [('path', '14', '01234'), ('path', '134', '01234'), ('star', '124', 'K'), ('paw', '24', '02314'), ('paw', '124', '02314'),
        ('paw', '234', 'K'), ('square', '12', None), ('square', '13', None), ('square', '123', None),
        ('diamond', '23', None), ('diamond', '12', None), ('diamond', '123', None), ('diamond', '14', 'D'), ('diamond', '124', 'D'),
        ('K4', '12', 'dense'), ('K4', '123', 'dense')]
seen = {}
for h, X, how in ROWS:
    E = ed(H[h]) | ed(' '.join('0' + c for c in X)); k = canon(E, True)
    assert k in pairs and k not in seen, (h, X); seen[k] = (h, X)
    if how == 'K': ok = canon(E1 if h == 'paw' else E0, True) == k
    elif how == 'D':
        sw = lambda F: {frozenset({0: 4, 4: 0}.get(v, v) for v in e) for e in F}
        ok = canon(sw(D1 if len(X) == 3 else D0), True) == k
    elif how == 'dense': ok = any(order_flexible(5, relabel([0] + list(p), E))[0] for p in permutations((1, 2, 3, 4)))
    elif how: o = tuple(map(int, how)); ok = paths(E, o) and order_flexible(5, relabel(o, E))[0]
    else:
        # source rule: y in X, z not in X adjacent (diamond: z low, y high), then H-y as a path from z
        os_ = [(0, y, z, s, t) for y, z, s, t in permutations((1, 2, 3, 4)) if str(y) in X and str(z) not in X
               and paths(E, (0, y, z, s, t)) and (h == 'square' or (z in (1, 4) and y in (2, 3)))]
        ok = bool(os_) and all(order_flexible(5, relabel(o, E))[0] for o in os_); how = 'paths %s' % (os_[0],)
    comp = sorted(tuple(sorted(e)) for e in map(frozenset, allE) if e not in E)
    print('  %-8s X=%-4s |E|=%d non-edges %s  %s  ok=%s' % (h, X, len(E), comp, how, ok)); assert ok
print('pairs matched with the table:', len(seen), 'of', len(pairs)); assert set(seen) == set(pairs)
# names of G in the table of the text, by their complements
NAMES = {'C5': '01 12 23 34 04', 'House': '01 12 23 34 04 02', 'K_{2,3}': '01 02 04 13 23 34', 'Gem': '01 12 23 04 14 24 34',
         'K_{2,3}+e': '01 02 04 13 23 34 12', 'K_{1,1,3}': '01 02 03 04 12 13 14', 'W4': '01 12 23 03 04 14 24 34',
         'K5-P3': '02 03 04 13 14 23 24 34', 'K5-e': '02 03 04 12 13 14 23 24 34'}
want = ['C5', 'House', 'K_{2,3}', 'House', 'Gem', 'K_{2,3}+e', 'House', 'K_{2,3}', 'K_{2,3}+e', 'K_{1,1,3}', 'Gem', 'K5-P3',
        'K_{2,3}+e', 'W4', 'K5-P3', 'K5-e']
for (h, X, _), nm in zip(ROWS, want):
    assert canon(ed(H[h]) | ed(' '.join('0' + c for c in X)), False) == canon(ed(NAMES[nm]), False), (h, X, nm)
k5 = canon({frozenset(e) for e in allE}, False)
assert {canon(ed(g), False) for g in NAMES.values()} == graphs - {k5} and len(NAMES) == 9
print('names of the nine graphs in the table: OK')
# --- tables (a)-(d) read from the tex: systems, targets, stated exchanges
import re
def rows4(lo, hi):
    seg = TEX[TEX.index(lo):TEX.index(hi)]; return [re.findall(r'\\txt\{(\d+)\}', l) for l in seg.split('\n') if l.count(r'\txt{') == 8]
R8 = rows4('tabletitle{finite:tab-kttp}', r'\case{$\{L_0,L_2\}\notin M$}'); assert len(R8) == 8
exch = re.findall(r'multicolumn\{4\}\{c\}\{\$(\d\d),\\ (\d\d),\\ (\d\d),\\ (\d\d)\$\}', TEX); assert len(exch) == 4
c1 = dict(L0='0', R4='4', L1='1', L2='20', L3='3102', R2='234', R3='3')
parts = [([r[:4] for r in R8[:4]], ('R0', 'R1', 'L4'), c1, E0), ([r[4:] for r in R8[:4]], ('R0', 'R1', 'L4'), c1, E1),
         ([r[:4] for r in R8[4:]], ('R1', 'R2', 'L4'), dict(L0='0', R4='4', L1='1', L2='201', L3='310', R0='04312', R3='3'), E1),
         ([r[4:] for r in R8[4:]], ('R1', 'R2', 'R3'), dict(L0='0', R4='4', L1='10', L2='2', L3='3201', L4='40213', R0='0431'), E1)]
for (rs, names, fix, E), ex in zip(parts, exch):
    for r in rs: assert ''.join(w[-1] for w in r[:3]) == r[3]; mk(E, **fix, **dict(zip(names, r[:3])))
    for (i, j), e in zip(((0, 1), (2, 3), (0, 2), (1, 3)), ex):
        d = [(a, b) for a, b in zip(rs[i][3], rs[j][3]) if a != b]; assert len(d) == 2 and d[0] == d[1][::-1] and set(d[0]) == set(e), (rs, e)
print('table (a)-(d) read from the text: systems, targets and exchanges OK')
# last table: stated pairs
m = 0
for i, l in enumerate(low):
    for j, tab in enumerate((LEFT, RIGHT)):
        for S, t in zip(fam[i, j], tab):
            A = terminal_matching(S); E_ = L(2) if i == 0 else L(1)
            if j == 1: p, q = A[E_], A[R(0)]; A[p], A[q] = q, p
            else: assert A[E_] == R(0)
            line = TEX.split('&'.join(r'\txt{%s}' % w for w in t.split()) + '&\n')[1].split('\n')[0]
            for a, x, b, y in re.findall(r'([LR])_(\d)([LR])_(\d)', line):
                assert A[(int(x), -1 if a == 'L' else 1)] == (int(y), -1 if b == 'L' else 1), (t, line); m += 1
assert m == 48; print('pairs stated in the diamond table: OK')
# --- general statement lemma finite:paths : all graphs on 0..4 with 012 and 234 induced
n = 0
free = [e for e in allE if e not in ((0,1),(1,2),(0,2),(2,3),(3,4),(2,4))]
for m in range(1 << len(free)):
    E = ed('01 12 23 34') | {frozenset(free[i]) for i in range(len(free)) if m >> i & 1}
    assert order_flexible(5, E)[0]; n += 1
print('two induced paths: %d of %d graphs flexible' % (n, n))
# --- crossing lemma, six-port lemma on six ports
P = list(range(6)); MM = list(all_matchings(P))
for a in MM:
    for m in MM: assert closes(a, m) == (not any(a[p] == m[p] for p in P))
for S1 in list(combinations(P, 2)) + list(combinations(P, 4)):
    for p in S1:
        for q in set(P) - set(S1):
            T = set(S1) - {p} | {q}
            for m in MM: assert any((s in S1) != (m[s] in S1) for s in P) or any((s in T) != (m[s] in T) for s in P)
pr = lambda a: {frozenset(i) for i in a.items()}
for a, b in combinations(MM, 2):
    c = pr(a) & pr(b)
    if c:
        for m in MM: assert closes(a, m) or closes(b, m) or c <= pr(m)
print('six-port and crossing statements: OK')
