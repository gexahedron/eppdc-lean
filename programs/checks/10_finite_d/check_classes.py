"""All pairs (G,x), G 2-connected of order six, x eligible: the four counts, and the match with the cases of 10_finite_d.
For every pair of this subsection: the order of the text is flexible (exhaustive, via ../flex) and the family of systems
named in the proof is valid and closes all 10395 exterior matchings."""
from families import *
from itertools import combinations, permutations
from collections import Counter
import subprocess
V = range(5); ALL = list(combinations(V, 2)); PERMS = list(permutations(V))
MS = list(all_matchings(starts(6)))

def conn(vs, E):
    vs = set(vs); seen = {min(vs)}; st = list(seen)
    while st:
        v = st.pop()
        for w in vs - seen:
            if frozenset((v, w)) in E: seen.add(w); st.append(w)
    return seen == vs
two = lambda vs, E: conn(vs, E) and all(conn(set(vs) - {v}, E) for v in vs)
def canon(E, X): return min((sorted(sorted(p[v] for v in e) for e in E), sorted(p[v] for v in X)) for p in PERMS)
def pairs():
    out = {}
    for code in range(1 << 10):
        E = {frozenset(e) for i, e in enumerate(ALL) if code >> i & 1}
        if not conn(V, E): continue                              # G - x connected
        for r in range(1, 5):                                    # x has a neighbour and a non-neighbour
            for X in combinations(V, r):
                if two(range(6), E | {frozenset((5, v)) for v in X}): out.setdefault(repr(canon(E, X)), (E, set(X)))
    return list(out.values())

def closing(fam, Ms=MS):
    u = {}
    for S in fam:
        A = terminal_matching(S); u[tuple(sorted(A.items()))] = A
    return all(any(closes(A, M) for A in u.values()) for M in Ms), len(u)

# ---- the decision of the text; every case returns (case name, order of V(H)+x with x = 5, builder) ----
def comp_types(E):
    """the labelling of F used in the text: returns (type, dict of names)"""
    F = {frozenset(e) for e in ALL} - E
    adj = {v: {w for w in V if frozenset((v, w)) in F} for v in V}
    d = sorted(len(a) for a in adj.values())
    return F, adj, d

SHAPES = {  # edges of F in the names of the text (H is the complement)
 'C5': 'ab bc cd de ea', 'P5': 'ub bv va at tu'.replace('ub bv va at tu', ''), }
NAMED = {   # H in the names of the text
 'P5': ('uvtab', 'uv ut vt va ab bu'), 'P4': ('abcdt', 'ab bc cd ta tb tc td'),
 'C3': ('abcuv', 'ua ub uc va vb vc uv'), 'C3+K2': ('abcuv', 'ua ub uc va vb vc'),
 'P3': ('abcuv', 'ua ub uc va vb vc ac uv'), 'P3+K2': ('abcuv', 'ua ub uc va vb vc ac'),
 '2K2': ('pqrst', 'pr ps qr qs tp tq tr ts'), 'C5': ('abcde', 'ab bc cd de ea'),
 'K2': ('pqrst', 'pr ps pt qr qs qt rs rt st'), '0': ('pqrst', 'pq pr ps pt qr qs qt rs rt st')}
def labellings(E):
    for name, (vs, es) in NAMED.items():
        es = es.split()
        if len(es) != len(E): continue
        L_ = [dict(zip(vs, p)) for p in PERMS if {frozenset((p[vs.index(a)], p[vs.index(b)])) for a, b in es} == E]
        if L_: return name, L_
    return None, []

def ordered(G, order):
    rk = {v: i for i, v in enumerate(order)}
    return {frozenset(rk[v] for v in e) for e in G}

def trees_case(G, A, B):
    """fincomp:trees: A = x..z, B = z.. both induced trees"""
    o = A + B[1:]; E = ordered(G, o); k = len(A) - 1
    fam, _ = concat(E, k, tree_family(k + 1, local(E, range(k + 1))), tree_family(6 - k, local(E, range(k, 6))))
    return o, E, fam

def pair_case(G, paw, u, x, relaxed, which):
    o = paw + [u, x]; E = ordered(G, o)
    con = {i: {(1, 0): 'a', (0, 1): 'b', (1, 1): 'c'}[(int(frozenset((i, 4)) in E), int(frozenset((i, 5)) in E))]
           for i in range(4) if frozenset((i, 4)) in E or frozenset((i, 5)) in E}
    assert (hyp_i if which == 1 else hyp_ii)(con), con
    new = [tuple(e) for e in E if max(e) > 3]; fam = []
    for kind, Ls in pair_schemes(4, con).items():
        for Sc in Ls:
            assert not scheme_errors(4, [4, 5], new, con, Sc)
            feed = next(w for w in Sc.values() if w[-1] == (2 if which == 1 else 1))
            FEEDS.add((which, con.get(0), con.get(1), con.get(2), kind, ''.join('bvacux'[i] if which == 1 else 'bavcux'[i] for i in feed)))
            fam += [combine(4, Sc, S) for S in relaxed]
    return o[::-1], *reverse(E, fam)
FEEDS = set()

def decide(name, n, X, G):
    """n: names -> vertices.  Returns None if this labelling is not the one chosen 'by symmetry' in the text."""
    x = 5; g = lambda s: [x if c == 'x' else n[c] for c in s]; I = lambda c: n[c] in X
    if name == 'C5': return None
    if name == 'P5':
        if I('a') or I('b'): return ('P5, a or b in X', *trees_case(G, g('xut'), g('tvab')))
        if I('u'): return ('P5, a,b not in X', *trees_case(G, g('xub'), g('bavt')))
    if name == 'P4':
        if I('t'): return None if I('a') else ('P4, t in X', *trees_case(G, g('xta'), g('abcd')))
        E, fam = five('none'); o = g('xbatcd'); assert ordered(G, o) == E; return ('P4, t not in X', o, E, fam)
    if name in ('C3', 'C3+K2'):
        if I('u') and not I('a'): return (name, *trees_case(G, g('xua'), g('avbc')))
    if name in ('P3', 'P3+K2'):
        if not I('v') or not I('u'):
            return (name + ', a centre missed', *trees_case(G, g('xavb'), g('buc'))) if I('a') and not I('v') else None
        if name == 'P3+K2':
            if not I('c'): return ('P3+K2, (i)', *pair_case(G, g('bvac'), n['u'], x, paw_relaxed()[1], 1))
            if I('a'): return ('P3+K2, (ii)', *pair_case(G, g('bavc'), n['u'], x, lemfour_paw(), 2))
            return None
        if X == {n['a'], n['u'], n['v']}:
            E, fam = five('03,15'); o = g('xubvac'); assert ordered(G, o) == E; return ('P3, a,u,v', o, E, fam)
        for j, Y in (('J1', 'uv'), ('J2', 'acuv'), ('J3', 'buv'), ('J4', 'abuv')):
            if X == {n[c] for c in Y}: return (j, None, None, None)
    if name == '2K2':
        if X >= {n[c] for c in 'pqrs'}:
            o = g('xprqst'); E = ordered(G, o); assert E == ED(OCT); return ('2K2, octahedron', o, E, None)
        # y = p, z = r, u = q, v = s
        if I('p') and not I('r'):
            o = g('xprtqs'); E = ordered(G, o)
            fam, WP = concat(E, 2, tree_family(3, ED('01 12')), diamond_free())
            w = [w for w, sl in WP.values() if sl == L(3)]
            assert w == [W('0513') if I('s') else W('513')], w
            return ('2K2, a paired vertex missed', o, E, fam)
    return None

if __name__ == '__main__':
    P = pairs(); cnt = Counter(); case = Counter(); rows = []
    for E, X in P:
        nb = {v: {w for w in V if frozenset((v, w)) in E} for v in V}
        if not two(V, E): cnt['fin:cut'] += 1; continue
        if len(E) == 10: cnt['complete H'] += 1; continue
        if any(len(nb[y]) == 2 and not nb[y] <= X for y in X): cnt['fin:degree'] += 1; continue
        name, Ls = labellings(E); G = E | {frozenset((5, v)) for v in X}
        if name == 'K2': cnt['fin:tables'] += 1; case['M'] += 1; continue
        res = next((r for r in (decide(name, n, X, G) for n in Ls) if r), None)
        assert res, ('UNMATCHED', name, E, X)
        if res[0][0] == 'J': cnt['fin:tables'] += 1; case[res[0]] += 1; continue
        cnt['this'] += 1; case[res[0]] += 1; c, o, OE, fam = res
        assert o[0] == 5 and ordered(G, o) == OE
        out = subprocess.run([os.path.join(H, '..', 'flex'), 'one', '6'] + ['%d%d' % tuple(sorted(e)) for e in OE], capture_output=True, text=True).stdout
        assert 'flexible 1' in out, (c, o, out)
        if fam is None:                                     # octahedron: the family depends on {L0,L2} in M or not
            for k in (1, 2):
                E1, f = octa(k); assert E1 == OE and all(not system_errors(6, OE, S) for S in f)
                Ms = [M for M in MS if (M[L(0)] == L(2)) == (k == 2)]; ok, m = closing(f, Ms); assert ok
                print('   octahedron case', k, len(f), 'systems close', len(Ms), 'matchings')
            m = '-'
        else:
            for S in fam: assert not system_errors(6, OE, S), (c, S)
            ok, m = closing(fam); assert ok, (c, o)
        nm = min(''.join(sorted(k for k, v in n.items() if v in X)) for n in Ls)
        rows.append((c, name, nm, len(fam or []), m, out.strip()))
    for r in sorted(rows): print(*r, sep=' | ')
    print('total', len(P), dict(cnt)); print(dict(case))
    print('feeding words of a^+:'); [print('  ', *f) for f in sorted(FEEDS, key=str)]
