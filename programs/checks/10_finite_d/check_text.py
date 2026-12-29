"""Reads build/parts/10_finite_d.tex: the words of its tables agree with words.py, the edge sums printed in the text are
correct, the small families are flexible, and the table of the 34 pairs agrees with the enumeration."""
import re
from families import *
from check_classes import (pairs, labellings, NAMED, V, canon, ordered, two)
T = open(os.path.join(H, '..', '..', 'parts', '10_finite_d.tex')).read()
sec = lambda lab: T[T.index(r'\label{%s}' % lab):T.index(r'\end{proof}', T.index(r'\label{%s}' % lab))]
txt = lambda s: re.findall(r'\\txt\{(\d+)\}', s)
def edges_of(ws):
    u = {}
    for w in ws:
        for a, b in zip(w, w[1:]): e = ''.join(sorted(a + b)); u[e] = u.get(e, 0) + 1
    return u
def parse_sum(s):
    s = s.replace('$', '').replace(' ', '').replace('\n', ''); u = {}
    for k, grp, single in re.findall(r'(\d?)\(([\d+]+)\)|(\d\d)', s):
        for e in (grp.split('+') if grp else [single]): u[e] = u.get(e, 0) + int(k or 1)
    return u
# five exchanges
rows = re.findall(r'\$\((\w_\d),(\w_\d)\)\$&\$\((.*?)\)\$&\$\((.*?)\)\$&\$(\d),(\d)\$&\s*\$(.*?)\$\\\\', sec('compl:five'), re.S)
assert len(rows) == 8
for i, (p, q, c1, c2, t1, t2, s) in enumerate(rows):
    a, b = txt(c1), txt(c2); assert edges_of(a) == edges_of(b) == parse_sum(s), (p, q)
    assert [w[-1] for w in a] == [w[-1] for w in b][::-1] and sorted(w[-1] for w in a) == [t1, t2]
    exp = {0: LOW, 1: UP}.get(i)
    if exp is None:
        w = FIVE['none' if i < 5 else '03,15'][1 + (i - 2) % 3]; exp = [(w[0] + w[2], w[1]), (w[0], w[1] + w[2])]
    assert [tuple(a), tuple(b)] == exp, (a, b, exp)
print('five-exchange table: 8 rows agree, edge sums and targets correct')
# relaxed paw, fincut:paw(ii) reversed
fam = paw_relaxed()[1]
rel = lambda st, x: (st == R(2) and x == (2, 1)) or all((v > st[0]) if st[1] > 0 else (v < st[0]) for v in x[1:])
assert all(not system_errors(4, ED(PAW), S, rel) for S in fam)
assert family_flexible([terminal_matching(S) for S in fam])[0] and not order_flexible(4, ED(PAW))[0]
print('relaxed paw (fincut:paw(ii)): 10 families valid, flexible; the order itself is not flexible')
# octahedron
s = sec('compl:octahedron'); x = txt(s); assert x[:4] == ['0', '1', '4', '5'] and [tuple(x[4:6]), tuple(x[6:8])] == OCTR
assert [' '.join(x[8 + 4 * i:11 + 4 * i]) for i in range(4)] == OCT3 and [x[11 + 4 * i] for i in range(4)] == [''.join(w[-1] for w in r.split()) for r in OCT3]
assert x[24:] == ['20', *OCT1[0], *OCT1[1], '201', *OCT2[0], *OCT2[1]], x[24:]
for l2, o in (('20', OCT1), ('201', OCT2)):
    for c in o: assert edges_of((l2,) + c) == parse_sum('2(01)+02+03+04+12')
for c in OCTR: assert edges_of(c) == parse_sum('02+03+04+2(14+15)+23+25+34')
for r in OCT3: assert edges_of(r.split()) == parse_sum('12+23+25+34+2(35+45)')
tr = [[z[-1] for z in r.split()] for r in OCT3]; ex = []
for i in range(4): ex.append(''.join(sorted(a for a, b in zip(tr[i], tr[(i + 1) % 4]) if a != b)))
assert ex == ['34', '45', '35', '45'], ex
print('octahedron: words, sums and exchanges agree')
# free diamond of 10_finite_c
rel = lambda st, z: (st == L(1) and 3 not in z) or all((v > st[0]) if st[1] > 0 else (v < st[0]) for v in z[1:])
D = diamond_free(); assert all(not system_errors(4, ED('01 02 12 13 23'), S, rel) for S in D) and family_flexible([terminal_matching(S) for S in D])[0]
print('diamond with a free start (degree:local(iii)): valid, flexible, path at 1^- avoids 3')
# table of pairs
P = {repr(canon(E, X)) for E, X in pairs() if two(V, E)}
key = {'P_5': 'P5', 'P_4': 'P4', 'C_3': 'C3', 'C_3+K_2': 'C3+K2', 'P_3': 'P3', 'P_3+K_2': 'P3+K2', 'K_2+K_2': '2K2'}
body = T[T.index(r'\label{compl:tab-pairs}') if r'\label{compl:tab-pairs}' in T else T.index(r'\tabletitle{compl:tab-pairs}'):]; seen = set(); n = 0
for l in body.splitlines():
    m = re.match(r'\$(.*?)\$&.*?&\$(.*?)\$&\$(.*?)\$&', l)
    if not m: continue
    name = key[m[1]]; vs, es = NAMED[name]; idx = dict(zip(vs, range(5)))
    if name == '2K2': idx = {'y': idx['p'], 'u': idx['q'], 'z': idx['r'], 'v': idx['s'], 't': idx['t']}
    E = {frozenset((vs.index(a), vs.index(b))) for a, b in es.split()}
    for X in m[2].replace('\\', '').replace(' ', '').split(','):
        Xs = {idx[c] for c in X}; k = repr(canon(E, Xs)); assert k in P and k not in seen, (l, X); seen.add(k); n += 1
        nb = lambda v: {next(iter(e - {v})) for e in E if v in e}
        assert all(len(nb(y)) > 2 or nb(y) <= Xs for y in Xs)
        o = [5 if c == 'x' else idx[c] for c in m[3].split(',')]; OE = ordered(E | {frozenset((5, v)) for v in Xs}, o); assert o[0] == 5 and len(set(o)) == 6
        import subprocess
        r = subprocess.run([os.path.join(H, '..', 'flex'), 'one', '6'] + ['%d%d' % tuple(sorted(e)) for e in OE], capture_output=True, text=True).stdout
        assert 'flexible 1' in r, (l, X, r)
print('table: %d pairs, pairwise non-isomorphic, all satisfy the hypotheses, all printed orders flexible' % n); assert n == 34
