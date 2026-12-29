"""Every pair (G,x) of the subsection up to isomorphism: the case analysis of fincut:reduction is followed literally (with
the symmetries it allows), the systems used by the cited lemmas are built, and it is checked that they close all exterior
matchings.  In addition each stated order is confirmed by the independent exhaustive program flex."""
import subprocess, itertools
from collections import Counter
from common import *
sys.path.insert(0, os.path.join(HERE, '..', '06_pair'))
import schemes as SC
from enumerate_pairs import *

def rank(order, E): r = {v: i for i, v in enumerate(order)}; return {frozenset(r[v] for v in e) for e in E}
def flex(E6): 
    a = [''.join(map(str, sorted(e))) for e in E6]
    return subprocess.run([os.path.join(HERE, '..', 'flex'), 'one', '6'] + a, capture_output=True, text=True).stdout.strip().endswith('flexible 1')
def sub(E, vs): return [tuple(e) for e in E if e <= set(vs)]
def relaxed_ok(st0, words):
    """sign condition, except that the start st0 may also use the paths in words (None = any path)"""
    def f(st, w):
        v, s = st
        # prefixes must be admitted during generation
        if all((u > v) if s > 0 else (u < v) for u in w[1:]): return True
        return st == st0 and (words is None or any(q[:len(w)] == w for q in words))
    return f
def is_real(st0, words):
    def g(S):
        w = S[st0]; v, s = st0
        return words is None or w in words or all((u > v) if s > 0 else (u < v) for u in w[1:])
    return g

# ---------- lemma fincut:paw: explicit families of the proof
def paw_systems(part):
    """systems of the proof in the order w,t,p,q = 0,1,2,3; part 'i' (relaxed at t^-) or 'ii' (relaxed at p^+)"""
    base = {'L0': '0', 'L1': '1', 'L2': '21', 'L3': '321', 'R0': '013', 'R1': '13', 'R2': '2', 'R3': '3'}
    def fam(b, A, B): return [{**b, x: b[x] + '0', y: b[y] + '2'} for x in A for y in B]
    F = fam(base, ('L1', 'L2', 'L3'), ('R0', 'R1'))
    if part == 'i': b = {**base, 'L1': '13', 'R1': '1'}; F += fam(b, ('L2', 'L3'), ('R0', 'L1'))
    else: b = {**base, 'L2': '2', 'R2': '21'}; F += fam(b, ('L1', 'L3'), ('R0', 'R1'))
    F = [sysm(d) for d in F]; PE = [(0, 1), (1, 2), (1, 3), (2, 3)]
    st0, ws = ((1, -1), [(1, 3), (1, 3, 2)]) if part == 'i' else ((2, 1), [(2, 1)])
    for s in F: assert not system_errors(4, PE, s, lambda st, w: relaxed_ok(st0, None)(st, w)) and is_real(st0, ws)(s), s
    ok, M = family_flexible([terminal_matching(s) for s in F]); assert ok, M
    # without relaxation the order is not flexible
    return F, order_flexible(4, PE)[0]
PI, n1 = paw_systems('i'); PII, n2 = paw_systems('ii')
PII = [{(3 - v, -s): tuple(3 - u for u in w) for (v, s), w in f.items()} for f in PII]
print('fincut:paw: 10 systems in each part, flexible; order flexible without relaxation:', n1, n2)

# ---------- concatenation, following the proofs of lem:greatest / fincut:concat
def fwords(n, F):
    slot = {s: (s, (s[0],)) for s in starts(n)}
    for a, b in sorted((tuple(sorted(e)) for e in F), key=lambda e: e[0] - e[1]):
        p, q = slot[(a, 1)], slot[(b, -1)]; slot[(b, -1)] = (p[0], p[1] + (b,)); slot[(a, 1)] = (q[0], q[1] + (a,))
    return {o: (w, s) for s, (o, w) in slot.items()}                         # start -> (word, pi(start))
def concat(E, k, SD, SR, expect=None):
    """D = 0..k, h = k greatest vertex of D, h+R = k..5; SD systems on D, SR on h+R (labels k..5)"""
    F = [e for e in E if min(e) < k < max(e)]; Wd = fwords(6, F); out = []
    if expect: st, w, p = expect; assert Wd[st] == (w, p), (Wd[st], expect)
    for A in SD:
        assert A[(k, 1)] == (k,)
        for B in SR:
            assert B[(k, -1)] == (k,)
            L = {**{s: w for s, w in A.items() if s != (k, 1)}, **{s: w for s, w in B.items() if s != (k, -1)}}
            P = {s: Wd[s][0] + L[Wd[s][1]][1:] for s in starts(6)}
            out.append(good(6, E, P))
    return out
def shift(F, k): return [{(v + k, s): tuple(u + k for u in w) for (v, s), w in f.items()} for f in F]
def D_sys(E, k): return list(all_systems(k + 1, sub(E, range(k + 1))))

def pair_family(E, SD, n=4):
    """all systems W*Sigma with the schemes of the proof of lem:pair; a=4, b=5"""
    con = {}
    for c in range(4):
        t = (frozenset((c, 4)) in E, frozenset((c, 5)) in E)
        if any(t): con[c] = {(1, 0): 'a', (0, 1): 'b', (1, 1): 'c'}[tuple(map(int, t))]
    assert SC.hyp_i(con) and frozenset((4, 5)) in E
    Ws = [w for L in SC.pair_schemes(4, con).values() for w in L]
    return [good(6, E, SC.combine(4, w, s)) for w in Ws for s in SD], con, Ws

def text_case(name, X):
    """case analysis of fincut:reduction; X is in the labelling of the text.  Returns (cite, data) or None if a symmetry is needed"""
    E = SHAPES[name]; X = set(X); miss = set(V) - X
    leaves = [v for v in V if len(nb(v, E)) == 1]
    if name in ('path', 'fork', 'star'):
        for y in leaves:
            if nb(y, E) & miss: return 'pairtest', [(y, z) for z in leaves if z != y]
        return ('TS', None) if name == 'path' and X == set('abde') else None
    if name == 'cricket': return ('pairtest', [('b', 'e')]) if 'b' in X else None
    if name == 'bull':
        if 'c' in X: return 'pairtest', [('c', 'd')]
        if 'a' in X and 'b' in X: return 'TS', None
        return ('pair', 'xebcad') if 'b' not in X else None
    if name == 'tail':
        if 'b' not in X: return None
        return ('pairtest', [('b', 'e')]) if miss & set('ac') else ('P', None)
    if name == 'square+leaf':
        ys = [y for y in 'bcd' if y in X and nb(y, E) & miss]; return 'pairtest', [(y, 'e') for y in ys]
    if name == 'butterfly':
        if set('bcde') <= X: return 'B', None
        return ('concat', 'xbcade') if 'c' not in X else None
    if name == 'diamond+leaf at low':
        if 'a' in X: return 'pairtest', [('a', 'e')]
        return ('concat', 'xdabce') if 'b' not in X else None
    if name == 'diamond+leaf at high':
        if 'b' in X: return 'pairtest', [('b', 'e')]
        if 'c' not in X: return None
        if {'a', 'd'} <= X: return 'D', None
        return ('concat' if 'd' in X else 'greatest', 'xcbdae')
    if set('bcd') <= X: return 'K', None
    return ('relaxed', 'ecadbx') if 'b' in X and 'd' not in X else None
RESORD = {'B': 'xbcade', 'T': 'xbaedc', 'S': 'xadebc', 'P': 'xbcade', 'K': 'xbcdae', 'D': 'xcbdae'}
LEM = {'B': edges('01,02,04,05,12,13,23,34,35,45'), 'T': edges('01,02,03,04,12,15,34,45'), 'S': edges('01,02,03,04,12,15,34,45,14'),
       'P': edges('01,02,03,12,13,23,34,45,05'), 'K': edges('01,02,03,05,12,13,14,23,24,34,45'), 'D': edges('01,03,04,05,12,14,23,24,34,45')}

def check(name, X):
    EH = SHAPES[name]
    for a in autos(EH):
        Y = {a[v] for v in X}; c = text_case(name, Y)
        if c: break
    assert c, ('uncovered', name, X)
    G = EH | {frozenset(('x', v)) for v in Y}; cite, d = c
    if cite == 'pairtest':
        assert d
        for y, z in d:
            assert (y, z) in pair_test(EH, Y) and z not in nb(y, EH), (name, Y, y, z)
            T = [v for v in V if v != y]; tl = [v for v in T if len(nb(v, EH) & set(T)) == 1 and v != z]
            for l in tl:                                                       # tree order with extreme leaves l, z
                mid = [v for v in T if v not in (l, z)]
                if len(tl) == 1: mid.sort(key=lambda v: frozenset((v, l)) not in EH)
                else: mid.sort(key=lambda v: len(nb(v, EH) & set(T)) == 1)
                E6 = rank([l] + mid + [z, y, 'x'], G); assert flex(E6), (name, Y, y, z)
                fam, _, _ = pair_family(E6, D_sys(E6, 3)); assert flexible(fam)
    elif cite in ('pair', 'relaxed'):
        E6 = rank(d, G); assert flex(E6)
        if cite == 'pair': fam, _, _ = pair_family(E6, D_sys(E6, 3))
        else:
            DE = sub(E6, range(4)); assert {frozenset(e) for e in DE} == norm_edges(edges('02,12,13,23'))
            SD = list(all_systems(4, DE, relaxed_ok((1, 1), None))); fam, con, Ws = pair_family(E6, SD)
            assert all(w[(4, -1)] == (4, 1) for w in Ws) and con[0] == 'b' and con[3] == 'a'
            assert family_flexible([terminal_matching(s) for s in SD])[0] and not order_flexible(4, DE)[0]
        assert flexible(fam)
    elif cite in ('concat', 'greatest'):
        E6 = rank(d, G); assert flex(E6)
        if cite == 'greatest': fam = concat(E6, 3, D_sys(E6, 3), shift(list(all_systems(3, [(0, 1), (1, 2)])), 3))
        else:
            PE = {'xbcade': PI}.get(d, PII); exp = {'xbcade': ((1, 1), (1, 3), (3, -1)), 'xdabce': ((1, 1), (1, 3), (3, -1)), 'xcbdae': ((5, -1), (5, 0, 3), (3, -1))}[d]
            assert D_sys(E6, 2) and {frozenset(e) for e in sub(E6, range(3))} == norm_edges([(0, 1), (1, 2)])
            fam = concat(E6, 2, D_sys(E6, 2), shift(PE, 2), exp)
        assert flexible(fam), (name, Y)
    else:
        k = next(k for k, (n, Z) in RES.items() if n == name and set(Z) == Y)
        assert (cite == 'TS' and k in 'TS') or cite == k
        E6 = rank(RESORD[k], G); assert E6 == norm_edges(LEM[k]) and flex(E6); return k
    return cite

if __name__ == '__main__':
    pairs = all_pairs(); cnt = Counter(); found = {}
    for E, X in pairs:
        name, p = shape(E); Y = ''.join(sorted(p[v] for v in X)); c = check(name, Y); cnt[c] += 1
        found[(name, min(''.join(sorted(a[v] for v in Y)) for a in autos(SHAPES[name])))] = c
    print('pairs', len(pairs), dict(cnt))
    # comparison with the table fincut:tab-pairs
    names = ['path', 'fork', 'star', 'cricket', 'bull', 'tail', 'square+leaf', 'butterfly', 'diamond+leaf at low', 'diamond+leaf at high', 'clique+leaf']
    ref = {'fincut:pairtest': 'pairtest', 'fincut:TS': 'TS', 'lem:pair': 'pair', 'fincut:P': 'P', 'fincut:concat': 'concat', 'fincut:B': 'B',
           'lem:greatest': 'greatest', 'fincut:D': 'D', 'pair:relaxed': 'relaxed', 'fincut:K': 'K'}
    tab = {}; i = -1
    for r in data('PAIRS'):
        if r[0]: i += 1
        for Y in re.findall(r'[a-e]+', r[1].replace('\\', '')):
            key = (names[i], min(''.join(sorted(a[v] for v in Y)) for a in autos(SHAPES[names[i]]))); assert key not in tab
            tab[key] = ref[re.search(r'cref\{(.*?)\}', r[2]).group(1)]
    assert set(tab) == set(found)
    for k in tab: assert found[k] == tab[k] or (tab[k] == 'TS' and found[k] in 'TS'), (k, tab[k], found[k])
    print('table fincut:tab-pairs agrees:', len(tab), Counter(tab.values()))
