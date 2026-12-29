"""Checks (3), (4) and the case M22 for parts/10_finite_e.tex."""
import os, subprocess, sys
from collections import Counter
from itertools import combinations, permutations
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [HERE, HERE + '/..', HERE + '/../06_pair']
from check_tables import ORD
from eppdc_check import all_systems, family_flexible, order_flexible, system_errors, terminal_matching, all_matchings, closes, starts

def orders():
    for nm in sorted(ORD):
        r = subprocess.run(['nice', '-n', '19', HERE + '/../flex', 'one', '6'] + ['%d%d' % e for e in ORD[nm]],
                           capture_output=True, text=True).stdout.strip()
        assert r.endswith('flexible 1'), (nm, r); print(nm, r)
    ok, bad = order_flexible(6, ORD['M20']); assert ok; print('M20 also by eppdc_check.order_flexible: True')

def m22():
    """reversed order 5<4<3<2<1<0 is written with ranks 0..5: D = K4 on 0..3, free start 2^+, a = 4, b = 5"""
    from schemes import pair_schemes, combine
    E = {frozenset((5 - a, 5 - b)) for a, b in ORD['M22']}
    K4 = list(combinations(range(4), 2)); assert {e for e in E if max(e) < 4} == {frozenset(e) for e in K4}
    con = {}
    for c in range(4):
        n = {v for v in (4, 5) if frozenset((c, v)) in E}; con[c] = {frozenset({4}): 'a', frozenset({5}): 'b'}[frozenset(n)]
    assert con == {0: 'a', 1: 'a', 2: 'b', 3: 'a'} and frozenset((4, 5)) in E
    rel = lambda st, w: st == (2, 1) or all((v > st[0]) if st[1] > 0 else (v < st[0]) for v in w[1:])
    assert not order_flexible(4, K4)[0] and order_flexible(4, K4, relaxed=rel)[0]
    mats = {}; n = 0; R = list(all_systems(4, K4, relaxed=rel))
    for L in pair_schemes(4, con).values():
        for sch in L:
            assert [(s, w) for s, w in sch.items() if w[-1] == 2] == [((5, -1), (5, 2))]        # 2^+ is fed by b^- with bq
            for s in R:
                G = combine(4, sch, s); assert not system_errors(6, E, G); n += 1
                A = terminal_matching(G); mats[tuple(sorted(A.items()))] = A
    assert all(any(closes(A, M) for A in mats.values()) for M in all_matchings(starts(6)))
    print('M22: relaxed K4 flexible (K4 itself is not);', n, 'combined systems valid; all 10395 matchings closed')

# ---- completeness ----
V = range(5); ALL = [frozenset(e) for e in combinations(V, 2)]; PERMS = list(permutations(V))
def conn(vs, E):
    vs = set(vs); seen = {min(vs)}; st = list(seen)
    while st:
        v = st.pop()
        for w in vs - seen:
            if frozenset((v, w)) in E: seen.add(w); st.append(w)
    return seen == vs
def canon(E, X):
    return min((tuple(sorted(tuple(sorted(p[v] for v in e)) for e in E)), tuple(sorted(p[v] for v in X))) for p in PERMS)
def nb(E, v): return {w for w in V if frozenset((v, w)) in E}

def treated_before(E, X):
    """the subsection of the source that treats (H,X), or None; hypotheses as stated in finite6.tex"""
    if len(E) == 10: return 'H complete (prop:dense)'
    if any(not conn(set(V) - {v}, E) for v in V): return 'fin:cut'
    for y in X:
        if len(nb(E, y)) == 2 and not nb(E, y) <= X: return 'fin:degree'
    F = [e for e in ALL if e not in E]; deg = sorted((sum(v in e for e in F) for v in V), reverse=True); D = tuple(deg)
    comp = 'fin:complement'
    if D == (2, 2, 2, 2, 2): raise AssertionError('F=C5 cannot occur: X would be V(H)')
    if D == (2, 2, 2, 1, 1): 
        tri = any(all(frozenset(p) in F for p in combinations(t, 2)) for t in combinations(V, 3))
        return comp                                             # P5 or C3+K2
    if D in ((2, 2, 1, 1, 0), (2, 2, 2, 0, 0)): return comp      # P4, C3
    if D[0] == 2:                                               # P3 or P3+K2
        b, = [v for v in V if sum(v in e for e in F) == 2]
        ac = {w for w in V if frozenset((b, w)) in F}; uv = set(V) - ac - {b}
        if b in X: assert uv <= X
        if not uv <= X: return comp                             # b and a centre are missed
        if frozenset(uv) in F: return comp                      # uv absent
        if b not in X and len(X & ac) == 1: return comp         # X = {a,u,v}
        return None
    if D == (1, 1, 1, 1, 0): return comp                        # two disjoint edges
    assert D == (1, 1, 0, 0, 0); return None

def completeness():
    seen = {}
    for code in range(1 << 10):
        E = frozenset(e for i, e in enumerate(ALL) if code >> i & 1)
        if not conn(V, E): continue
        for r in range(2, 5):
            for X in combinations(V, r):
                G = set(E) | {frozenset((v, 5)) for v in X}
                if all(conn(set(range(6)) - {v}, G) for v in V): seen.setdefault(canon(E, X), (E, set(X)))
    c = Counter(); left = set()
    for k, (E, X) in seen.items():
        t = treated_before(E, X); c[t or 'left open'] += 1
        if t is None: left.add(k)
    mine = {nm: canon([frozenset(v - 1 for v in e) for e in ORD[nm] if 0 not in e], [e[1] - 1 for e in ORD[nm] if e[0] == 0]) for nm in ORD}
    assert len(set(mine.values())) == 12 and set(mine.values()) == left
    print('pairs (G,x) of order six:', len(seen), dict(c)); print('left open = the twelve pairs of the table: True')
    # the proposition: all pairs satisfying hypothesis (i) or (ii) are covered
    for E, X in seen.values():
        if len(E) == 9: assert canon(E, X) in mine.values()

if __name__ == '__main__':
    orders(); m22(); completeness()
