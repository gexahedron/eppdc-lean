"""Lemma pair:relaxed, brute force: D = paw 02,12,13,23 in the order 0,1,2,3 (not flexible; it becomes flexible when the
arm at 1^+ may be any path from 1).  For all neighbourhoods in {1,2,3} of the pair a=4, b=5 with first contact 1
the schemes of the proof are combined with the relaxed systems for every exterior matching (10395 each)."""
import itertools
from schemes import *
from check_pair import new_edges
from eppdc_check import *
P = [(0, 2), (1, 2), (1, 3), (2, 3)]
rel = lambda st, w: st == (1, 1) or all((v > st[0]) if st[1] > 0 else (v < st[0]) for v in w[1:])
assert not order_flexible(4, P)[0] and order_flexible(4, P, relaxed=rel)[0]
R = list(all_systems(4, P, relaxed=rel)); Ms = list(all_matchings(starts(6)))
key = lambda A: tuple(sorted(A.items()))
n = 0
for pat in itertools.product('abc', '-abc', '-abc'):
    con = {i + 1: t for i, t in enumerate(pat) if t != '-'}
    if not (hyp_i(con) or hyp_ii(con)): continue
    E = P + new_edges(4, con, 4, 5) + [(4, 5)]; mats = {}
    for L in pair_schemes(4, con).values():
        for W in L:
            for s in R:
                G = combine(4, W, s); assert not system_errors(6, E, G), (pat, W, s)
                A = terminal_matching(G); mats[key(A)] = A
    for M in Ms: assert any(closes(A, M) for A in mats.values()), (pat, M)
    n += 1
print('relaxed paw: contact patterns', n, ', all exterior matchings closed')
