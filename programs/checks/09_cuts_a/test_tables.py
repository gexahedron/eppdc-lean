"""The two explicit tables of the part (option A/B of the sweep and of the singleton lemma, the two-mark insertion)
are checked through constructions.py; here the cited systems of s:lower and the conditional orders are checked."""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
from collections import Counter
import itertools
from constructions import flexible, validate, edges_between, fam
def adjacency(E):
    adj = {}
    for a, b in E: adj.setdefault(a, set()).add(b); adj.setdefault(b, set()).add(a)
    return adj
def check(order, adj, members, label):
    v = order[0]; E = edges_between(adj, order, order)
    for S in members:
        validate(S, order, adj, E, order, lambda p: (v, 1, None) if p in ('F', 'G') else (p[0], p[1], None))
        assert len(S['F']) > 1 and len(S['G']) > 1
    print(label, len(members), 'systems valid; flexible:', flexible(members))
w = lambda s: tuple(int(c) for c in s)
adj = adjacency([(0,1),(0,2),(1,2),(1,3),(2,3)]); mem = []
for f, l, r in itertools.product([('0132','021'),('021','0132')], [('10','20','31'),('1','20','310')], [('123','2'),('12','23')]):
    mem.append({'F': w(f[0]), 'G': w(f[1]), (1,-1): w(l[0]), (2,-1): w(l[1]), (3,-1): w(l[2]), (1,1): w(r[0]), (2,1): w(r[1]), (3,1): w('3')})
check([0,1,2,3], adj, mem, 'strong diamond')
for nm, miss, cols in [('square', ['24','35'], ['152 1543 52314 23','152 15234 5413 23']), ('diamond', ['24'], ['1532 1543 52314 253','1532 15234 5413 253']),
                       ('paw', ['24','25'], ['1532 1543 5314 23','1532 1534 5413 23'])]:
    adj = adjacency([(a,b) for a in range(1,6) for b in range(a+1,6) if '%d%d'%(a,b) not in miss]); mem = []
    for c, sw, l, r in itertools.product(cols, (0,1), [('31','412'),('312','41')], [('345','4'),('34','45')]):
        F, G, L5, R2 = map(w, c.split())
        if sw: F, G = G, F
        mem.append({'F': F, 'G': G, (2,-1): w('21'), (3,-1): w(l[0]), (4,-1): w(l[1]), (5,-1): L5, (2,1): R2, (3,1): w(r[0]), (4,1): w(r[1]), (5,1): w('5')})
    check([1,2,3,4,5], adj, mem, 'v complete to ' + nm)
for nm, E, ex in [('square', '01 12 23 03', ((0,-1),(1,-1))), ('paw', '02 12 13 23', ((0,-1),(3,-1))), ('diamond', '01 02 12 13 23', ((1,-1),(2,-1))),
                  ('triangle with leaf z,c,a,b', '01 12 13 23', ((0,1),(1,1)))]:
    adj = adjacency([(int(e[0]), int(e[1])) for e in E.split()])
    print('conditional order,', nm, 'excluded', ex, ':', 'works' if fam('S', [0,1,2,3], adj, excl=ex) else 'FAILS')
