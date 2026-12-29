"""Families of systems used in the proofs of 10_finite_d, built from the constructions of the lemmas that are cited."""
import sys, os, itertools
H = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [H, os.path.join(H, '..'), os.path.join(H, '..', '06_pair')]
from eppdc_check import *
from words import *
from schemes import pair_schemes, combine, hyp_i, hyp_ii, scheme_errors

W = lambda t: tuple(int(c) for c in t)
ED = lambda t: {frozenset((int(e[0]), int(e[1]))) for e in t.split()}
L = lambda i: (i, -1)
R = lambda i: (i, 1)

def five(kind):
    """the 32 systems of the five-exchange lemma"""
    add, a, b, c = FIVE[kind]; out = []
    ext = lambda t: [(t[0] + t[2], t[1]), (t[0], t[1] + t[2])]
    for l, u, p, q, r in itertools.product(LOW, UP, ext(a), ext(b), ext(c)):
        S = {L(0): '0', R(5): '5', L(1): l[0], L(2): l[1], R(3): u[0], R(4): u[1], L(3): p[0], L(4): p[1],
             R(0): q[0], R(1): q[1], R(2): r[0], L(5): r[1]}
        out.append({s: W(w) for s, w in S.items()})
    return ED(BASE + ' ' + add), out

def paw_relaxed():
    """order w,t,p,q = 0,1,2,3; the word 21 at 2^+ violates the sign condition"""
    out = []
    pos = [{R(0): '0132', R(1): '13'}, {R(0): '013', R(1): '132'}]
    neg = [{L(1): '10', L(2): '21', L(3): '321'}, {L(1): '1', L(2): '210', L(3): '321'}, {L(1): '1', L(2): '21', L(3): '3210'}]
    rel = [{L(1): '10', R(2): '21', L(3): '321'}, {L(1): '1', R(2): '21', L(3): '3210'}]
    for p in pos:
        for n in neg: out.append({L(0): '0', R(3): '3', R(2): '2', **p, **n})
        for n in rel: out.append({L(0): '0', R(3): '3', L(2): '2', **p, **n})
    return ED(PAW), [{s: W(w) for s, w in S.items()} for S in out]

def tree_family(n, E):
    """systems of lem:trees on a tree with vertices 0..n-1, leaf 0 first and leaf n-1 last (path, or star with centre 1)"""
    if E == {frozenset((i, i + 1)) for i in range(n - 1)}:
        m = n - 1; out = []
        subs = [set(c) for r in range(m) for c in itertools.combinations(range(1, m), r)]
        for I in subs:
            for J in subs:
                S = {(v, s): (v,) for v in range(n) for s in (-1, 1)}
                q = [0] + sorted(I) + [m]
                for a, b in zip(q, q[1:]): S[R(a)] = tuple(range(a, b + 1))
                q = [0] + sorted(J) + [m]
                for a, b in zip(q, q[1:]): S[L(b)] = tuple(range(b, a - 1, -1))
                out.append(S)
        return out
    assert n == 4 and E == ED('01 12 13')
    out = []
    for f in itertools.permutations([None, 0]):
        for g in itertools.permutations([None, 2, 3]):
            if g[0] == 3: continue
            S = {L(0): (0,), R(2): (2,), R(3): (3,)}
            for s, base, t in zip([L(1), L(2), L(3), R(0), R(1)], [(1,), (2, 1), (3, 1), (0, 1), (1,)], f + g):
                S[s] = base + ((t,) if t is not None else ())
            out.append(S)
    return out

def spans(n, F):
    """F-words and F-permutation (procedure of lem:spans)"""
    slot = {s: (s, (s[0],)) for s in starts(n)}
    for a, b in sorted((tuple(sorted(e)) for e in F), key=lambda e: e[0] - e[1]):
        (s, w), (t, v) = slot[R(a)], slot[L(b)]
        slot[L(b)], slot[R(a)] = (s, w + (b,)), (t, v + (a,))
    return {s: (w, sl) for sl, (s, w) in slot.items()}

def concat(E, k, FD, FR):
    """lem:greatest with D on 0..k, h = k, and h+R on k..5; FR systems are given on 0.. and shifted"""
    n = 6; F = {e for e in E if min(e) < k < max(e)}; WP = spans(n, F); out = []
    for S in FD:
        for T in FR:
            Lam = dict(S); T = {(v + k, s): tuple(x + k for x in w) for (v, s), w in T.items()}
            assert S[R(k)] == (k,) and T[L(k)] == (k,)
            for s, w in T.items():
                if s != L(k): Lam[s] = w
            out.append({s: w + Lam[p][1:] for s, (w, p) in WP.items()})
    return out, WP

def local(E, vs):
    vs = list(vs); return {frozenset(vs.index(v) for v in e) for e in E if e <= set(vs)}

def diamond_free():
    """degree:local(iii): diamond on 0..3 without 03, free path at 1^-, transcribed from 10_finite_c.tex"""
    out = []
    for r1, r2 in (('12', '23'), ('123', '2')):
        for row in ('0231 10 21 3102', '0132 120 201 31', '0132 1 201 3120', '0231 12 201 310'):
            a, b, c, d = row.split()
            S = {L(0): '0', R(3): '3', R(1): r1, R(2): r2, R(0): a, L(1): b, L(2): c, L(3): d}
            out.append({s: W(w) for s, w in S.items()})
    return out

def lemfour_paw():
    rel = lambda st, w: st == R(1) or all((v > st[0]) if st[1] > 0 else (v < st[0]) for v in w[1:])
    return list(all_systems(4, ED('02 12 13 23'), relaxed=rel))

def octa(case):
    out = []
    for l, r, t in itertools.product(OCT1 if case == 1 else OCT2, OCTR, OCT3):
        t = t.split()
        S = {L(0): '0', L(1): '1', R(4): '4', R(5): '5', L(2): '20' if case == 1 else '201', L(3): l[0], L(4): l[1],
             R(0): r[0], L(5): r[1], R(1): t[0], R(2): t[1], R(3): t[2]}
        out.append({s: W(w) for s, w in S.items()})
    return ED(OCT), out

def reverse(E, sysl, n=6):
    f = lambda v: n - 1 - v
    return {frozenset(map(f, e)) for e in E}, [{(f(v), -s): tuple(map(f, w)) for (v, s), w in S.items()} for S in sysl]
