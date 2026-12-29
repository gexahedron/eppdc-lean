"""Checks for Section fin:degree.  All words are read from the saved part file parts/10_finite_c.tex.
Run: python3 check_degree.py   (single process; first compile: c++ -O2 -std=c++17 -o flex flex.cpp)"""
import os, re, subprocess, sys
from collections import defaultdict
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.dirname(HERE)); sys.path.insert(0, HERE)
from eppdc_check import (norm_edges, starts, is_path, is_arm, system_errors, terminal_matching, all_matchings,
                         closes)
import enumerate_pairs as EP
sys.stdout.reconfigure(line_buffering=True)
FLEX = os.path.join(HERE, 'flex')
def family_flexible(fam):
    """compiled exact test (mode fam of flex.cpp); the ports are the keys of the matchings"""
    ports = sorted(fam[0]); ix = {p: i for i, p in enumerate(ports)}
    data = '%d %d\n' % (len(ports), len(fam)) + '\n'.join(' '.join(str(ix[A[p]]) for p in ports) for A in fam)
    return subprocess.run([FLEX, 'fam'], input=data, capture_output=True, text=True, check=True).stdout.strip() == '1', None
def order_flexible(n, edges):
    out = subprocess.run([FLEX, 'one', str(n)] + ['%d%d' % tuple(e) for e in edges], capture_output=True, text=True, check=True).stdout
    return 'flexible 1' in out, out
TEX = open(os.path.join(HERE, '../../parts/10_finite_c.tex')).read()
N = {}
for i in range(6): N['L%d' % i] = (i, -1); N['R%d' % i] = (i, 1)
INV = {v: k for k, v in N.items()}
W = lambda t: tuple(int(c) for c in t)
E = lambda s: norm_edges([(int(e[0]), int(e[1])) for e in s.split()])

def words(row): return re.findall(r'\\txt\{(\d+)\}', row)
def rows_between(a, b, ncol):
    """rows with ncol words of all tables between the texts a and b (a further \\txt cell with targets is allowed)"""
    body = TEX[TEX.index(a):]; body = body[:body.index(b)]
    out = []
    for tab in re.findall(r'\\midrule(.*?)\\bottomrule', body, re.S):
        for line in tab.replace('\n', ' ').split(r'\\'):
            cells = line.split('&')
            if '$(' in line or len(cells) < ncol + 1: continue
            w = words('&'.join(cells[:-1])); assert len(w) == ncol, line
            out.append((w, cells[-1]))
    return out
def texpairs(cell):
    cell = re.sub(r'[ $\\,]', '', cell)
    toks = re.findall(r'([A-Z]_\d|[A-Zij])', cell)
    toks = [t.replace('_', '') for t in toks]
    return {frozenset(p) for p in zip(toks[::2], toks[1::2])}
def sys_of(**kw): return {N[k]: W(v) for k, v in kw.items()}
FREE = (1, -1)
free = lambda st, w: True if st == FREE else all((v > st[0]) if st[1] > 0 else (v < st[0]) for v in w[1:])
nwords = [0]
def verify(n, edges, S, relaxed=None):
    err = system_errors(n, edges, S, relaxed); assert not err, (S, err); nwords[0] += len(S)
def pairs_of(S, rename={}, drop=()):
    A = terminal_matching(S)
    return {frozenset((rename.get(INV[p], INV[p]), rename.get(INV[q], INV[q]))) for p, q in A.items() if INV[p] not in drop and INV[q] not in drop}

UP = [('12', '23'), ('123', '2')]
LOCAL = {}
G4 = {'i': E('02 12 13 23'), 'ii': E('02 03 12 23'), 'iii': E('01 02 12 13 23'), 'iv': E('01 12 23 03'),
      'v': E('01 02 03 12 13 23'), 'vi': E('01 02 03 12 23'), 'vii': E('02 03 12 13 23'), 'viii': E('02 03 12 13')}
# (i),(ii): relaxed systems of lem:four, transposed as in the text
src = open(os.path.join(HERE, '../../parts/07_branch.tex')).read()
fam = []
for ln in src.splitlines():
    m = re.search(r'\$([PQ])_(\d)\$ &', ln)
    if m and 'txt' in ln:
        b, c, d, e, f, g = words(ln)
        fam.append(dict(L0='0', R0=b, L1=c, R1=d, L2=e, R2=f, L3=g, R3='3'))
assert len(fam) == 8
sw = {'0': '1', '1': '0', '2': '2', '3': '3'}
LOCAL['i'] = []; LOCAL['ii'] = []
for w in fam:
    assert w['L1'] == '1'
    u = dict(w); u['L1'], u['R1'] = w['R1'], w['L1']; LOCAL['i'].append(sys_of(**u))
    v = {k[0] + sw[k[1]]: ''.join(sw[c] for c in x) for k, x in w.items()}
    assert v['L0'] == '0' and v['L1'] == '1'
    v['L1'], v['R1'] = v['R1'], v['L1']; LOCAL['ii'].append(sys_of(**v))
# (iii)
R = rows_between(r'\case{Diamond without $03$', r'\case{Square in cyclic', 4)
assert len(R) == 4
LOCAL['iii'] = []
tg = [cell.strip() for _, cell in R]; tg = [re.search(r'(\d{4})', t).group(1) for t in tg]
for (w, _), t in zip(R, tg):
    assert ''.join(x[-1] for x in w) == t and '3' not in w[1]
    for a, b in UP: LOCAL['iii'].append(sys_of(L0='0', R3='3', R1=a, R2=b, **dict(zip(('R0', 'L1', 'L2', 'L3'), w))))
ex = [''.join(sorted({p for p, q in zip(tg[i], tg[(i + 1) % 4]) if p != q})) for i in range(4)]
assert ex == ['12', '01', '12', '02'] and all(sum(p != q for p, q in zip(tg[i], tg[(i + 1) % 4])) == 2 for i in range(4))
# (iv)
R = rows_between(r'\case{Square in cyclic', r'\case{Complete graph', 4); assert len(R) == 4
LOCAL['iv'] = []
for w, cell in R:
    for k, (a, b) in enumerate(UP):
        S = sys_of(L0='0', R3='3', R1=a, R2=b, **dict(zip(('R0', 'L1', 'L2', 'L3'), w))); LOCAL['iv'].append(S)
        U, o = (('R1', 'R2'), ('R2', 'R1'))[k]
        assert pairs_of(S, {U: 'U'}, ('R3',)) == texpairs(cell), (w, cell)
# (v)-(vii)
R = rows_between(r'\tabletitle{degree:tab-link}', 'The words of each row use each', 4); assert len(R) == 12
for i, (w, cell) in enumerate(R):
    key = ('v', 'vi', 'vii')[i // 4]
    for k, (a, b) in enumerate(UP):
        S = sys_of(L0='0', R3='3', R1=a, R2=b, **dict(zip(('R0', 'L1', 'L2', 'L3'), w))); LOCAL.setdefault(key, []).append(S)
        P = pairs_of(S, {('R1', 'R2')[k]: 'j'})
        P = {p for p in P if 'R3' not in p}
        assert P == texpairs(cell), (w, cell, P)
# (viii)
R = rows_between(r'\tabletitle{degree:tab-square}', 'Each row uses every edge of the square', 5); assert len(R) == 8
LOCAL['viii'] = []
def ident(S, a, b):
    A = {INV[p]: INV[q] for p, q in terminal_matching(S).items()}
    P = {frozenset(x) for x in A.items()} - {frozenset((a, A[a])), frozenset((b, A[b]))}
    assert A[a] != b
    return P | {frozenset((A[a], A[b]))}
for i, (w, cell) in enumerate(R):
    S = sys_of(L0='0', R2='2', R3='3', **dict(zip(('R0', 'L1', 'R1', 'L2', 'L3'), w))); LOCAL['viii'].append(S)
    P = pairs_of(S, {}, ('L0', 'L2')) if i < 4 else ident(S, 'L0', 'L2')
    if i < 4: assert frozenset(('L0', 'L2')) in pairs_of(S)
    assert P == texpairs(cell), (w, cell, P)
for k, fam in LOCAL.items():
    for S in fam: verify(4, G4[k], S, free)
    ok, bad = family_flexible([terminal_matching(S) for S in fam]); assert ok, (k, bad)
    print('local (%s): %d families valid, flexible' % (k, len(fam)))

# bipartite
B = E('01 03 12 14 23 24 25 34 45')
R = rows_between(r'\begin{lemma}\label{degree:bipartite}', r'\begin{lemma}\label{degree:full}', 4)
assert len(R) == 4
FB = []
for w, cell in R:
    for a in (('10', '21'), ('1', '210')):
        for b in (('301', '412'), ('3012', '41')):
            for c in (('345', '4'), ('34', '45')):
                S = sys_of(L0='0', R5='5', L1=a[0], L2=a[1], L3=b[0], L4=b[1], R3=c[0], R4=c[1], **dict(zip(('R0', 'R1', 'R2', 'L5'), w)))
                verify(6, B, S); FB.append(S)
                s = {v[-1]: k for k, v in S.items() if INV[k] in ('L3', 'L4')}[2]
                t = {v[-1]: k for k, v in S.items() if INV[k] in ('R3', 'R4')}[4]
                P = {p for p in pairs_of(S, {INV[s]: 'i', INV[t]: 'j'}) if p <= {'R0', 'R1', 'R2', 'L5', 'i', 'j'}}
                assert P == texpairs(cell), (w, cell, P)
FB5 = []
for S in FB:
    T = dict(S); T[N['R0']] = (0,) + S[N['L5']]; T[N['L5']] = (5,) + S[N['R0']]
    verify(6, B | E('05'), T); FB5.append(T)
for nm, f in (('without 05', FB), ('with 05', FB5)):
    ok, bad = family_flexible([terminal_matching(S) for S in f]); assert ok, bad
    print('bipartite', nm, len(f), 'systems, flexible')

# full: simulate the selection for every exterior matching
FE = E('01 03 04 05 12 14 23 24 25 34 45')
R = rows_between(r'\tabletitle{degree:tab-full}', 'We verify that every choice described', 4); assert len(R) == 12
PART = {'N': R[:4], 'S': R[4:8], 'T': R[8:]}
def full_systems(first, part, top):
    for i, (w, cell) in enumerate(PART[part]):
        if first: low = dict(L1='1', L2='210', L3='301' if part == 'N' else '3012', L4='4032' if part == 'N' or i > 1 else '403')
        else: low = dict(L1='10', L2='2', L3='301', L4='40321' if part == 'N' else '4032')
        yield sys_of(L0='0', R5='5', R3=top[0], R4=top[1], **low, **dict(zip(('R0', 'R1', 'R2', 'L5'), w))), cell
TOPS = (('345', '4'), ('34', '45')); FULL = {}
for first, part in ((1, 'N'), (1, 'S'), (0, 'N'), (0, 'T')):
    for k, top in enumerate(TOPS):
        for S, cell in full_systems(first, part, top):
            verify(6, FE, S)
            V, o = (('R4', 'R3'), ('R3', 'R4'))[k]; K = 'L4' if first else 'L2'
            rn = {V: 'V', K: 'K'}
            if part == 'N': P = pairs_of(S, {}, ('L0', 'R5', 'L3'))
            else: P = ident(S, *(('L1', 'L3') if first else ('L3', 'L4'))); P = {p for p in P if 'L0' not in p and 'R5' not in p}
            P = {frozenset(rn.get(x, x) for x in p) for p in P}
            assert P == texpairs(cell), (first, part, cell, P)
            FULL.setdefault((first, part, k), []).append(terminal_matching(S))
def supp(M, a, b):
    a, b = N[a], N[b]; assert M[a] != b
    M = dict(M); p, q = M.pop(a), M.pop(b); M[p], M[q] = q, p; return M
cnt = defaultdict(int)
for M in all_matchings(starts(6)):
    m = M
    if M[N['L0']] != N['L2']:
        first = 1; m = supp(m, 'L0', 'L2')
        if m[N['L1']] != N['L3']: part = 'N'; m = supp(m, 'L1', 'L3')
        else: part = 'S'; m = {p: q for p, q in m.items() if INV[p] not in ('L1', 'L3')}
    else:
        first = 0; m = supp(m, 'L0', 'L1')
        if m[N['L3']] != N['L4']: part = 'N'; m = supp(m, 'L3', 'L4')
        else: part = 'T'; m = {p: q for p, q in m.items() if INV[p] not in ('L3', 'L4')}
    for k, o in enumerate(('R3', 'R4')):
        if m[N['R5']] != N[o]:
            assert any(closes(A, M) for A in FULL[first, part, k]), (first, part, k, M); cnt[first, part] += 1
print('full: selection procedure closes all 10395 matchings', dict(cnt))

# lem degree:free and the final table: build the systems on G for each pair and test all matchings
def fwords(n, F):
    word = {s: (s[0],) for s in starts(n)}; slot = {s: s for s in starts(n)}
    for u, v in sorted(F, key=lambda e: e[0] - e[1]):
        a, b = slot[u, 1], slot[v, -1]; word[a] += (v,); word[b] += (u,); slot[u, 1], slot[v, -1] = b, a
    return {w: s for s, w in slot.items()}, word          # pi, words
PATH3 = E('01 12')
assert not order_flexible(4, [(0, 1), (1, 2), (2, 3), (0, 3)])[0] and order_flexible(3, [(0, 1), (1, 2)])[0]
assert not family_flexible([terminal_matching(FB[0])])[0]
from eppdc_check import all_systems
def prefix(xadj, Qedges, T, second=None):
    """order x,y,z,t,u,v = 0..5; xadj = neighbours of x among 1,3,4,5; T = families on Q (0..3);
    second = neighbours > 2 of the second vertex (default: only 3, the situation of lem degree:free(ii)); for other
    values T must consist of systems, and the construction is the one of lem:greatest with trivial arm at h^+"""
    F = sorted({(0, v) for v in xadj if v > 2} | {(1, v) for v in second or (3,)}); pi, wd = fwords(6, F)
    if second is None: assert pi[1, 1] == (3, -1) and wd[1, 1] == (1, 3)
    edges = PATH3 | {frozenset(a + 2 for a in e) for e in Qedges} | norm_edges(F); fam = []
    for Sg in all_systems(3, PATH3):
        assert Sg[2, 1] == (2,)
        for Th in T:
            assert Th[0, -1] == (0,)
            La = {s: w for s, w in Sg.items() if s != (2, 1)}
            La.update({(s[0] + 2, s[1]): tuple(a + 2 for a in w) for s, w in Th.items() if s != (0, -1)})
            S = {s: wd[s] + La[pi[s]][1:] for s in starts(6)}
            verify(6, edges, S); fam.append(terminal_matching(S))
    return edges, fam
H = {}
def he(s): return [tuple(e.split('-')) for e in s.split()]
H['C5'] = he('h1-h2 h2-h3 h3-h4 h4-h5 h5-h1'); H['House'] = he('w-u w-v u-v v-b b-a a-u')
K23 = he('p-1 p-2 p-3 q-1 q-2 q-3'); H['K23'] = K23; H['K23+12'] = K23 + [('1', '2')]; H['K113'] = K23 + [('p', 'q')]
H['Gem'] = he('a-b b-c c-d u-a u-b u-c u-d'); H['K5-P3'] = he('y-p y-q p-q p-r p-s q-r q-s r-s')
key = {'$C_5$': 'C5', 'House': 'House', '$K_{2,3}$': 'K23', '$K_{2,3}+12$': 'K23+12', 'Gem': 'Gem', '$K_5-P_3$': 'K5-P3', '$K_{1,1,3}$': 'K113'}
body = TEX[TEX.index(r'\tabletitle{degree:tab-pairs}'):]; body = body[body.index(r'\midrule') + 8:body.index(r'\bottomrule')]
found = []; tested = conc = 0
for line in body.replace('\n', ' ').split(r'\\'):
    if '&' not in line: continue
    c = [x.strip() for x in line.split('&')]
    h = H[key[c[0]]]; y, z, t = [x.replace('_', '') for x in c[1].strip('$()').split(',')]
    vs = sorted({v for e in h for v in e}); sets = c[3].strip('$').replace('_', '').split(r',\ ')
    for X in sets:
        X = re.findall(r'h\d|[a-z\d]', X); assert y in X and z not in X
        nbh = lambda v: {a if b == v else b for a, b in h if v in (a, b)}
        assert nbh(y) == {z, t}
        ix = {v: i for i, v in enumerate(vs)}
        found.append(EP.canon([(ix[a], ix[b]) for a, b in h], [ix[v] for v in X]))
        rest = [v for v in vs if v not in (y, z, t)]; adj = lambda a, b: b in nbh(a)
        how = c[4]
        ge = h + [('x', v) for v in X]
        if 'local' in how:
            part = re.search(r'\((\w+)\)', how).group(1); good = 0
            for u, v in (rest, rest[::-1]):
                o = ['x', y, z, t, u, v]; r = {a: i for i, a in enumerate(o)}
                Qe = {frozenset((r[a] - 2, r[b] - 2)) for a, b in h if y not in (a, b)}
                if Qe != G4[part]: continue
                good = 1; ed, fam = prefix([r[a] for a in X], Qe, LOCAL[part])
                assert ed == norm_edges([(r[a], r[b]) for a, b in ge]); break
            assert good
            ok, bad = family_flexible(fam); assert ok, bad
        else:
            if c[2] == 'Path':
                o = ['x', y, z]
                while len(o) < 6: o += [v for v in vs if v not in o and adj(o[-1], v)]
                assert o[-1] == t
            elif 'greatest' in how:
                I = [y] + rest; w = [v for v in I if v not in X][0]; o0 = [v for v in I if v != w]
                assert t in X
                o = ['x', t, w, z] + o0             # star order l,c,r,s of lem:trees(ii)
            else:
                I = sorted([y] + rest, key=lambda v: v not in X); o = ['x', I[0], z, I[1], t, I[2]]
            r = {a: i for i, a in enumerate(o)}; ge2 = norm_edges([(r[a], r[b]) for a, b in ge])
            if 'bipartite' in how: assert ge2 == (B | E('05') if len(X) == 3 else B)
            if 'full' in how: assert ge2 == FE
        r = {a: i for i, a in enumerate(o)}; ge2 = [(r[a], r[b]) for a, b in ge]
        if 'greatest' in how:
            Qe = {frozenset((r[a] - 2, r[b] - 2)) for a, b in ge if min(r[a], r[b]) > 1}; assert len(Qe) == 3
            ed, fam = prefix([r[a] for a in X], Qe, list(all_systems(4, Qe)), [r[a] for a in nbh(o[1]) if r[a] > 2])
            assert ed == norm_edges(ge2) and family_flexible(fam)[0]; conc += 1
        ok, bad = order_flexible(6, ge2); assert ok, (c[0], X, bad); tested += 1
want = [(EP.canon(E_, X_)) for E_, X_, _ in EP.classify()['fin:degree']]
assert len(found) == len(set(found)) and set(found) == set(want)
print('final table: %d pairs, all distinct, equal to the enumerated set; all orders exhaustively flexible' % tested)
assert conc == 7; print('concatenations of two trees by lem:greatest: %d, families flexible' % conc)
print('words verified (with repetitions across systems):', nwords[0]); print('ALL CHECKS PASSED')
