"""The five direct constructions (B, T/S, P, K, D): words are read from the part file; every system is validated; the
stated edge sums, targets and exchanges are checked; and for each of the 10395 exterior matchings the family that the
proof prescribes for it contains a system that closes it."""
from itertools import permutations
from common import *

def pr(m, a, b): return m[IDX[S(a)]] == IDX[S(b)]
def ex(t, u): return ''.join(sorted(a for a, b in zip(t, u) if a != b)) if sum(a != b for a, b in zip(t, u)) == 2 else None
def tgt(words): return ''.join(w[-1] for w in words)
def app(w, c): assert w[-1] == c[0]; return w + c[1:]
BASE = {1: {'L0': '0', 'L1': '1', 'L2': '20'}, 2: {'L0': '0', 'L1': '1', 'L2': '201'}}
def run(name, E, fams, pick):
    """fams: key -> list of systems (dict name->word); pick(m) -> key"""
    V = {k: [good(6, E, d) for d in L] for k, L in fams.items()}
    used = {}
    for m in MS:
        ks = pick(m); used[ks[0]] = used.get(ks[0], 0) + 1
        assert any(any(cl(a, m) for a in V[k]) for k in ks), (name, ks, m)
    print(name, 'systems', {k: len(v) for k, v in V.items()}, 'all matchings closed by the prescribed family', used)
def joined(N, grp): 
    g = {IDX[S(x)] for x in grp}; return any(N[i] not in g for i in g)
def induced(m, p, q):
    p, q = IDX[S(p)], IDX[S(q)]; n = list(m); a, b = m[p], m[q]; assert a != q; n[a] = b; n[b] = a; n[p] = n[q] = None; return n

# ---------- B
E = edges('01,02,04,05,12,13,23,34,35,45')
up = [dict(zip(('R1', 'R2', 'R3'), (app(p, c) for p, c in zip(('123', '23', '3'), q)))) for q in permutations(('3', '345', '354'))]
for u in up: assert count(u.values()) == esum('12+2(23)+34+35+2(45)')
r1 = data('B-I'); F1 = []
for r in r1:
    w = [tx(c)[0] for c in r]; assert tgt(w[:3]) == w[3]
    d = {**BASE[1], 'L3': '3102', 'R4': '4', 'R5': '5', 'R0': w[0], 'L5': w[1], 'L4': w[2]}
    assert count([d['L2'], d['L3']] + w[:3]) == esum('2(01+02+04+05+13)+12+34+35')
    F1 += [{**d, **u} for u in up]
T = [tx(r[3])[0] for r in r1]; assert [ex(T[0], T[1]), ex(T[2], T[3]), ex(T[0], T[2]), ex(T[1], T[3])] == ['12', '12', '13', '23']
r2 = data('B-II'); F2 = []
for r, e in zip(r2, ('01+02+04+13', '04+2(05)+12+13+34+35')):
    for c in r[1:3]: assert count(tx(c)) == esum(e)
    assert sorted(tgt(tx(r[1]))) == sorted(tgt(tx(r[2]))) == r[3].strip('$').split(',') and tgt(tx(r[1])) != tgt(tx(r[2]))
for i in (1, 2):
    for j in (1, 2):
        d = {**BASE[2], 'R4': '4', 'R5': '5'}; d['L3'], d['L4'] = tx(r2[0][i]); d['R0'], d['L5'] = tx(r2[1][j])
        F2 += [{**d, **u} for u in up]
run('B', E, {'I': F1, 'II': F2}, lambda m: ['II'] if pr(m, 'L0', 'L2') else ['I'])

# ---------- T, S
rows = data('TS')
for g, rr in (('T', rows[:8]), ('S', rows[8:])):
    E = edges('01,02,03,04,12,15,34,45' + (',14' if g == 'S' else '')); fam = {}; low = {}
    for r in rr:
        key = r[1].strip('$'); sit = 1 if key[0] in 'ab' else 2
        ws = dict(zip(('L3', 'L4', 'L5', 'R0', 'R1'), (tx(c)[0] for c in r[2:7])))
        star = [k for k, c in zip(ws, r[2:7]) if '^*' in c]; dag = 'dagger' in r[5]
        assert len(star) == 2 and all(ws[k][-1] == '4' and '3' not in ws[k] for k in star)
        d = {**BASE[sit], 'R2': '2', 'R5': '5', 'R4': '4', 'R3': '3' if dag else '34', **ws}
        assert count(d.values()) == esum('2(01+02+03+04+12+15' + ('+14' if g == 'S' else '') + ')+34+45'), (g, key)
        beta = ['R0', 'R4'] if dag else ['R3', 'R4']; assert all(d[k][-1] == '4' and '5' not in d[k] for k in beta)
        if dag: assert d['R0'] == '034'
        lo = re.findall(r'[LR]_\d', r[7]); lo = [x.replace('_', '') for x in lo]; low[key] = lo
        assert sorted(d[k][-1] for k in lo) == (['1', '1', '2', '2'] if sit == 1 else ['0', '0', '2', '2'])
        upper = [k for k in d if k not in lo and k not in (('L0', 'L2') if sit == 1 else ('L1', 'L2'))]; assert len(upper) == 6
        fixed3 = [k for k in upper if k not in star + beta + ['R5']]; assert len(fixed3) == 1 and d[fixed3[0]][-1] == '3'
        assert fixed3 == ['R3'] if dag else fixed3[0] in ('L4', 'L5')
        fam[key] = [{**d, a: app(d[a], '43'), } for a in star]
        fam[key] = [{**f, b: app(f[b], '45')} for f in fam[key] for b in beta]
    for a, b, x, y in (('a', 'b', 'L4', 'R1' if g == 'T' else 'R0'),):
        assert set(low[a]) - set(low[b]) == {x} and set(low[b]) - set(low[a]) == {y}
    assert all(low[k] == low[k + "'"] for k in 'abc')
    F = {k: fam[k] + fam[k + "'"] for k in 'abc'}; F['d'], F['e'] = fam['d'], fam['e']
    def pick(m):
        if not pr(m, 'L0', 'L2'):
            N = induced(m, 'L0', 'L2'); k = [k for k in 'ab' if joined(N, low[k])]; assert k; return k[:1]
        N = induced(m, 'L1', 'L2')
        if joined(N, low['c']): return ['c']
        return ['d'] if N[IDX[S('L3')]] == IDX[S('R2')] else ['e']
    run(g, E, F, pick)

# ---------- P
E = edges('01,02,03,12,13,23,34,45,05'); fam = {}; low = {}
for r in data('P'):
    key = r[0].strip('$'); sit = 1 if key[0] in 'ab' else 2
    d = {**BASE[sit], 'R0': '054', 'R4': '4', 'R5': '5', 'R2': '23', 'R3': '3', **dict(zip(('L3', 'L4', 'L5', 'R1'), (tx(c)[0] for c in r[1:5])))}
    assert count(d.values()) == esum('2(01+02+03+12+13+23+05)+34+45'), key
    lo = low[key] = [x.replace('_', '') for x in re.findall(r'[LR]_\d', r[5])]
    assert sorted(d[k][-1] for k in lo) == (['1', '1', '2', '2'] if sit == 1 else ['0', '0', '2', '2'])
    u = 'R1' if key[0] in 'ac' else 'L5'; assert d[u][-1] == '3' and u not in lo
    fam[key] = []
    for a in ('R2', 'R3'):
        f = {**d, a: app(d[a], '34')}
        for b in (a, 'R4'): fam[key].append({**f, b: app(f[b], '45')})
for a, b in ('ab', 'cd'):
    assert set(low[a]) - set(low[b]) == {'L5'} and set(low[b]) - set(low[a]) == {'R1'}
F = {k: fam[k] + fam[k + "'"] for k in 'abcd'}
def pick(m):
    p, two = ('L1', 'cd') if pr(m, 'L0', 'L2') else ('L0', 'ab')
    N = induced(m, p, 'L2'); k = [k for k in two if joined(N, low[k])]; assert k; return k[:1]
run('P', E, F, pick)

# ---------- K
def cyc(T, want):
    got = [ex(T[i], T[(i + 1) % 4]) for i in range(4)]; assert got == want.split(), (got, want)
    for i in range(4): assert got[i] != got[i - 1]
E = edges('01,02,03,05,12,13,14,23,24,34,45'); rk = data('K')
U2 = [{'R3': '3', 'R5': '5', 'R2': '2345', 'R4': '4'}, {'R3': '3', 'R5': '5', 'R2': '234', 'R4': '45'}]
left, right = [], []
for r in rk:
    w = [tx(c)[0] for c in r]
    assert tgt(w[:3]) == w[3] and count(w[:3]) == esum('01+02+03+05+12+14+23+34+2(13+24)')
    left.append((dict(zip(('R1', 'L4', 'L5'), w[:3])), w[3])); v = w[4:]
    assert v[0][-1] + v[1][-1] + v[3][-1] == v[4] and v[2][-1] == '0' and count(v[:4]) == esum('2(05+13+14+24)+02+03+12+23+34+45')
    right.append((dict(zip(('R0', 'R1', 'L4', 'L5'), v[:4])), v[4]))
cyc([t for _, t in left], '23 34 23 24'); cyc([t for _, t in right], '23 24 23 34')
F = {'I': [{**BASE[1], 'L3': a, 'R0': b, **l, **u} for a, b in (('301', '05412'), ('3012', '0541')) for l, _ in left for u in U2],
     'IIa': [{**BASE[2], 'L3': '30', 'R0': '05412', **l, **u} for l, _ in left for u in U2],
     'IIb': [{**BASE[2], 'L3': '3012', **l, **u} for l, _ in right for u in U2]}
def pick(m):
    if not pr(m, 'L0', 'L2'): return ['I']
    N = induced(m, 'L1', 'L2'); return ['IIb'] if N[IDX[S('L0')]] == IDX[S('L3')] else ['IIa']
run('K', E, F, pick)

# ---------- D
E = edges('01,03,04,05,12,14,23,24,34,45'); C = {'L0': '0', 'R3': '34', 'R4': '4', 'R5': '5'}
def ext(d, u): return [{**d, u: app(d[u], '45')}, {**d, 'R4': '45'}]
t1 = [[tx(c)[0] for c in r] for r in data('D-1')]; F = {k: [] for k in ('1A', '1B', '2A', '2B')}
for w in t1:
    assert tgt(w[:3]) == w[3] and count(w[:3]) == esum('2(05)+01+03+04+12+14+23+24+45')
    d = {**C, 'L1': '1', 'L2': '210', 'R0': w[0], 'L3': w[1], 'L5': w[2]}
    for k, u, q in (('1A', 'R2', {'R1': '142', 'L4': '403', 'R2': '234'}), ('1B', 'R1', {'R2': '243', 'L4': '4032', 'R1': '14'})):
        assert count(q.values()) == esum('03+04+14+23+24+34'); F[k] += ext({**d, **q}, u)
cyc([w[3] for w in t1], '23 12 13 12'); a, b = [], []
for r in data('D-2'):
    w = [tx(c)[0] for c in r]; d = {**C, 'L1': '10', 'L2': '2', 'L3': '301'}; e = esum('2(04+05+12+14+23+24)+03+34+45')
    assert tgt(w[:3]) == w[3] and tgt(w[4:7]) == w[7]; a.append(w[3]); b.append(w[7])
    A = {'L4': '403', 'R2': '234', 'R0': w[0], 'R1': w[1], 'L5': w[2]}; B = {'R2': '243', 'R0': w[4], 'L4': w[5], 'L5': w[6], 'R1': w[8]}
    assert count(A.values()) == e and count(B.values()) == e; F['2A'] += ext({**d, **A}, 'R2'); F['2B'] += ext({**d, **B}, 'R1')
cyc(a, '13 23 12 23'); cyc(b, '13 12 23 12')
def pick(m):
    if not pr(m, 'L0', 'L2'): N = induced(m, 'L0', 'L2'); k = '1'; base = ['L1', 'L3', 'L4', 'L5', 'R0']
    else: N = induced(m, 'L0', 'L1'); k = '2'; base = ['L2', 'L3', 'L4', 'L5', 'R0']
    o = [k + s for s, x in (('A', 'R1'), ('B', 'R2')) if joined(N, base + [x])]; assert o; return o[:1]
run('D', E, F, pick)
print('direct constructions: OK')
