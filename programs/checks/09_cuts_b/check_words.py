"""Checks of the explicit words of part 09_cuts_b.   Run: nice -n 19 python3 check_words.py
 A  lem:paw: the seven paw systems; the paw closes every matching except ag bc df eh; the full construction of the
    proof, for all flexible orders v,J with |J| = 2, 3, all sets N(x) in J, all (|J|=2) / 400 random (|J|=3) exterior
    matchings, the final family being tested as a system of the whole graph that closes the matching.
 B  three triangles at v: all assignments; edges, ends, connectedness of the exchanges.
 C  strong double systems on K_{2,p} and for the triangle J with U = J-A: systems, exchanges, flexibility.
 D  lemma on relaxed pairs: brute force over all graphs on 4+2 vertices with the paw order (all contact sets of y,x).
 E  bridge between B and a triangle: brute force."""
import sys, os, itertools, random
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import eppdc_check as E
random.seed(1)
W = lambda s: tuple(int(c) for c in s)
key = lambda A: frozenset(frozenset(p) for p in A.items())

# ------------------------------------------------------------------ A
PE = [(0, 2), (1, 2), (1, 3), (2, 3)]
name = dict(zip('abcdefgh', E.starts(4)))
def pawsys(b, d, e, f, g): return dict(zip(E.starts(4), map(W, ['0', b, '1', d, e, f, g, '3'])))
def pairs(txt): return frozenset(frozenset((name[p[0]], name[p[1]])) for p in txt.split())
rows = [(('02', '132', '21', '23', '3120'), 'ag bd ce fh'), (('0231', '12', '2', '23', '3120'), 'ag bc de fh'),
        (('023', '132', '21', '2', '3120'), 'ag bh ce df'), (('0231', '123', '2', '2', '3120'), 'ag bc dh ef'),
        (('0231', '12', '20', '23', '312'), 'ae bc dg fh'), (('0231', '123', '20', '2', '312'), 'ae bc dh fg'),
        (('0213', '132', '20', '2', '321'), 'ae bh cg df')]
paws = []
for r, p in rows:
    s = pawsys(*r); assert not E.system_errors(4, PE, s), r; assert key(E.terminal_matching(s)) == pairs(p), r; paws.append(s)
bad = [M for M in E.all_matchings(E.starts(4)) if not any(E.closes(E.terminal_matching(s), M) for s in paws)]
assert [key(M) for M in bad] == [pairs('ag bc df eh')]
print('A1: 7 paw systems valid, exactly one unanswered matching: ag bc df eh')

PREFER = [False]                                        # prefer tail systems in which v^+ is trivial (case 2)
def solve(systems, M):
    if PREFER[0]:
        for s in systems:
            if len(s[(0, 1)]) == 1 and E.closes(E.terminal_matching(s), M): return s
    for s in systems:
        if E.closes(E.terminal_matching(s), M): return s
def construct(k, tail_edges, NJ, M):
    """vertices x,s,v,t = 0,1,2,3, J = 4..3+k.  tail_edges on {2,4,..}; M exterior matching on real starts."""
    n = 4 + k; a, b, c, d, e, f, g, h = [name[z] for z in 'abcdefgh']; o = ('o', 0); p = (2, 1)
    nb = sorted(NJ); pi = {s: s for s in E.starts(n)}; WW = {s: (s[0],) for s in E.starts(n)}
    if nb:
        pi[(0, 1)] = (nb[-1], -1); WW[(0, 1)] = (0, nb[-1])
        for i, j in enumerate(nb):
            pi[(j, -1)] = (nb[i-1], -1) if i else (0, 1); WW[(j, -1)] = (j, 0, nb[i-1]) if i else (j, 0)
    m = {pi[s]: pi[t] for s, t in M.items()}              # matching on the slots
    P = [a, b, c, d, e, f, g, h]; J = [(j, q) for j in range(4, n) for q in (-1, 1)]
    # tail in local labels 0=v, 1..k = J
    loc = lambda s: (0, -1) if s == o else (0, 1) if s == p else (s[0] - 3, s[1]); glo = {loc(s): s for s in [o, p] + J}
    up = lambda w: tuple(2 if z == 0 else z + 3 for z in w)
    F = ('f', 0); mm = dict(m)                            # in M the start (2,1) = v^+ is p; the paw's v^+ is F
    mm[F] = o; mm[o] = F; Pp = [a, b, c, d, e, F, g, h]; ren = lambda s: F if s == f else s
    pawA = [({ren(s): w for s, w in q.items()}, {ren(s): ren(t) for s, t in E.terminal_matching(q).items()}) for q in paws]
    Q = [o, p] + J
    def tailsolve(MT):
        th = solve(TS[key_t], {loc(s): loc(t) for s, t in MT.items()}); assert th
        A = E.terminal_matching(th); return {glo[s]: up(w) for s, w in th.items()}, {glo[s]: glo[t] for s, t in A.items()}
    key_t = (k, tuple(sorted(tail_edges)))
    cross = [z for z in Pp if mm[z] not in Pp]; assert F in cross and len(cross) % 2 == 0
    exc = {a: g, g: a, b: c, c: b, e: h, h: e}
    def induced(M0, A, S1):                               # M0/A on S1
        r = {}
        for s in S1:
            t = M0[s]
            while t in A: t = M0[A[t]]
            r[s] = t
        return r
    case = None
    if set(cross) == {F, d}:
        MP = {z: mm[z] for z in Pp if z not in (F, d)}
        if MP == exc: case = 'exceptional'
        else:
            MP[d] = F; MP[F] = d; paw, A = next(q for q in pawA if E.closes(q[1], MP)); case = 'only d'
            th, B = tailsolve(induced(mm, A, Q))
    else:
        case = 'general'
        for paw, A in pawA:                               # existence guaranteed by lem:conditional: search
            for q2 in TS[key_t]:
                B = {glo[s]: glo[t] for s, t in E.terminal_matching(q2).items()}
                if E.closes({**A, **B}, mm): break
            else: continue
            th = {glo[s]: up(w) for s, w in q2.items()}; break
        else: raise AssertionError('lem:conditional fails')
    if case != 'exceptional':
        L = {s: w for s, w in paw.items() if s != F}; q = B[o]
        for s in [p] + J: L[s] = th[s] + paw[F][1:] if s == q else th[s]
        opts = [L]
    else:
        MT = {z: mm[z] for z in Q if z != o and mm[z] != d}; MT[o] = mm[d]; MT[mm[d]] = o
        th, B = tailsolve(MT); L = {s: th[s] for s in [p] + J}; q = B[o]
        L.update({a: W('0'), c: W('1'), h: W('3'), b: W('02'), e: W('20'), g: W('312')})
        if q != p:
            case += ' 1'; L[q] = th[q] + (3, 1); L[d] = W('123'); opts = [L]
        else:
            case += ' 2'; assert th[p] == (2,)
            q = next(s for s in J if 2 in th[s] and th[s][-1] != 2); i = th[q].index(2); S = th[q][i:]
            L1 = dict(L); L1[q] = th[q][:i+1] + (3, 1); L2 = dict(L1)
            L1[p] = S; L1[d] = (1, 2, 3); L2[p] = (2, 3); L2[d] = (1,) + S; opts = [L1, L2]
    # final arms of the real graph
    edges = PE + [(0, j) for j in nb] + [tuple(2 if z == 0 else z + 3 for z in e_) for e_ in tail_edges]
    good = 0
    for L in opts:
        fin = {s: WW[s] + L[pi[s]][1:] for s in E.starts(n)}
        assert not E.system_errors(n, edges, fin), E.system_errors(n, edges, fin)
        good += E.closes(E.terminal_matching(fin), M)
    assert good >= 1 and (case != 'exceptional 2' or good == 1), case
    return case
def exceptional(k, NJ, num):
    nb = list(NJ); inv = {(0, 1): (nb[0], -1)} if nb else {}; Ms = []
    for i, j in enumerate(nb): inv[(j, -1)] = (nb[i+1], -1) if i + 1 < len(nb) else (0, 1)
    iv = lambda z: inv.get(z, z)
    for _ in range(num):
        m = {}
        for u, w in [('a', 'g'), ('b', 'c'), ('e', 'h')]: m[iv(name[u])] = iv(name[w]); m[iv(name[w])] = iv(name[u])
        s = [iv(z) for z in [name['d'], (2, 1)] + [(j, g_) for j in range(4, 4 + k) for g_ in (-1, 1)]]; random.shuffle(s)
        m.update(zip(s[::2], s[1::2])); m.update(zip(s[1::2], s[::2])); Ms.append(m)
    return Ms
TS = {}; import collections; cnt = collections.Counter(); ntails = collections.Counter()
for k in (2, 3):
    alle = list(itertools.combinations(range(k + 1), 2))
    for r in range(len(alle) + 1):
        for T in itertools.combinations(alle, r):
            if not any(0 in e for e in T): continue
            sy = list(E.all_systems(k + 1, T))
            if not E.family_flexible([E.terminal_matching(s) for s in sy], E.starts(k + 1))[0]: continue
            TS[(k, tuple(sorted(T)))] = sy; ntails[k] += 1
            for q in range(k + 1):
                for NJ in itertools.combinations(range(4, 4 + k), q):
                    if k == 2: Ms = E.all_matchings(E.starts(6))
                    else:
                        Ms = []
                        for _ in range(400):
                            s = E.starts(7); random.shuffle(s); Ms.append({**dict(zip(s[::2], s[1::2])), **dict(zip(s[1::2], s[::2]))})
                        # random matchings that reach the exceptional case ag, bc, eh with d leaving the paw
                        Ms += exceptional(k, NJ, 100)
                    for M in Ms: cnt[(k, construct(k, T, NJ, M))] += 1
# |J| = 4, only exceptional matchings, preferring the case that the arm at v^+ is trivial in the tail
PREFER[0] = True; alle = list(itertools.combinations(range(5), 2)); tried = 0
while ntails[4] < 12:
    T = tuple(sorted(random.sample(alle, random.randint(5, 7))))
    if (4, T) in TS or sum(0 in e_ for e_ in T) not in (2, 3): continue
    sy = list(E.all_systems(5, T)); by = {}
    for q in sy:                                         # one system for every terminal matching and trivial/nontrivial v^+
        by.setdefault((key(E.terminal_matching(q)), len(q[(0, 1)]) == 1), q)
    sy = list(by.values())
    if not sy or not E.family_flexible([E.terminal_matching(q) for q in sy], E.starts(5))[0]: continue
    TS[(4, T)] = sy; ntails[4] += 1
    for q in range(5):
        NJ = random.sample(range(4, 8), q)
        for M in exceptional(4, sorted(NJ), 40): cnt[(4, construct(4, T, NJ, M))] += 1
print('A2: flexible tails', dict(ntails), 'matchings by case', dict(cnt), 'all closed by valid systems')

# ------------------------------------------------------------------ helpers for families
def connected(verts, eds):
    verts = list(verts); seen = {verts[0]}; st = [verts[0]]
    while st:
        u = st.pop()
        for p in eds:
            if u in p:
                for w in p:
                    if w not in seen: seen.add(w); st.append(w)
    return seen == set(verts)
def check_family(n, edges, fams, starts, origin_sign, label):
    """fams: list of dicts start -> word"""
    ends = []
    for s in fams:
        assert set(s) == set(starts)
        for st, w in s.items():
            v, sg = origin_sign(st); assert w[0] == v and E.is_path(edges, w) and all((z > v) if sg > 0 else (z < v) for z in w[1:]), (label, st, w)
        use = E.edge_uses(s); assert set(use) == E.norm_edges(edges) and set(use.values()) == {2}, (label, use)
        assert all(sum(w[-1] == v for w in s.values()) == 2 for v in range(n)); ends.append({st: w[-1] for st, w in s.items()})
    for x in ends:
        ex = set()
        for y in ends:
            df = [s for s in x if x[s] != y[s]]
            if len(df) == 2 and x[df[0]] == y[df[1]] and x[df[1]] == y[df[0]]: ex.add(frozenset((x[df[0]], x[df[1]])))
        assert connected(range(n), ex), (label, x, ex)
    mats = [dict((s, next(t for t in x if t != s and x[t] == x[s])) for s in x) for x in ends]
    if 2 * n <= 14: assert E.family_flexible(mats, list(starts))[0], label
    return len(fams)

# ------------------------------------------------------------------ B
A_, V_, B_ = [0, 1, 2], 3, [4, 5, 6]; ed = [(i, i + 4) for i in range(3)] + [(i, 3) for i in range(3)] + [(3, i + 4) for i in range(3)]
row1 = []; row2 = []
for t in itertools.permutations(range(4)):              # t[0] target of v, t[i+1] target of i; 0..2 = b_j / a_j, 3 = stop at v
    if any(t[i + 1] == i for i in range(3)): continue
    r = {(3, 1): (3,) if t[0] == 3 else (3, t[0] + 4)}; q = {(3, -1): (3,) if t[0] == 3 else (3, t[0])}
    for i in range(3):
        r[(i, 1)] = (i, i + 4, 3) + (() if t[i + 1] == 3 else (t[i + 1] + 4,)); q[(i + 4, -1)] = (i + 4, i, 3) + (() if t[i + 1] == 3 else (t[i + 1],))
    row1.append(r); row2.append(q)
fix = {(i, -1): (i,) for i in range(3)}; fix.update({(i + 4, 1): (i + 4,) for i in range(3)})
print('B: three triangles,', check_family(7, ed, [{**fix, **r, **q} for r in row1 for q in row2], E.starts(7), lambda s: s, 'B'), 'systems')

# ------------------------------------------------------------------ C
def strong(n, edges, groups, swap, label):
    """groups: list of (names, [tuples of words]); names like F, G, L1, R1; swap: also interchange F and G"""
    fams = []
    for ch in itertools.product(*[g[1] for g in groups]):
        s = {}
        for (nm, _), c in zip(groups, ch): s.update({a: W(b) for a, b in zip(nm, c)})
        fams.append(s)
        if swap: q = dict(s); q['F'], q['G'] = s['G'], s['F']; fams.append(q)
    os_ = lambda st: (0, 1) if st in 'FG' else (int(st[1]), 1 if st[0] == 'R' else -1)
    st = ['F', 'G'] + [c + str(i) for i in range(1, n) for c in 'LR']
    assert all(len(s['F']) > 1 and len(s['G']) > 1 for s in fams); print('C:', label, check_family(n, edges, fams, st, os_, label), 'systems')
strong(4, [(0, 1), (0, 2), (1, 3), (2, 3)], [(('L1', 'L2', 'L3'), [('10', '20', '31'), ('1', '20', '310')]), (('R3',), [('3',)]),
       (('F', 'R1'), [('0132', '1'), ('01', '132')]), (('G', 'R2'), [('023', '2'), ('02', '23')])], False, 'K_{2,2}')
strong(5, [(0, 1), (0, 2), (0, 3), (1, 4), (2, 4), (3, 4)], [(('L1', 'L2', 'L3', 'L4'), [('10', '20', '302', '41'), ('1', '20', '302', '410')]),
       (('R2', 'R4'), [('243', '4')]), (('F', 'R1'), [('0142', '1'), ('01', '142')]), (('G', 'R3'), [('034', '3'), ('03', '34')])], True, 'K_{2,3}')
strong(5, [(0, 1), (0, 4), (1, 2), (1, 3), (2, 3), (2, 4), (3, 4)], [(('F', 'L4', 'R4'), [('01342', '40', '4')]), (('R2', 'R3'), [('234', '3'), ('23', '34')]),
       (('L1', 'L2'), [('10', '21'), ('1', '210')]),
       (('G', 'L3', 'R1'), [('0423', '31', '12'), ('042', '321', '13'), ('0421', '32', '13'), ('0423', '312', '1')])], False, 'triangle J, U = J-A')

# ------------------------------------------------------------------ D
cnt = [0, 0]
for cy in range(8):
    for cx in range(8):                                  # contacts among 1,2,3 = p,v,q of y=4 and x=5
        y = {i + 1 for i in range(3) if cy >> i & 1}; x = {i + 1 for i in range(3) if cx >> i & 1}
        if 1 not in y | x or (3 in y) == (3 in x) or not (y - x): continue
        ed = PE + [(4, 5)] + [(i, 4) for i in y] + [(i, 5) for i in x]
        ok, M = E.order_flexible(6, ed); cnt[0] += 1; cnt[1] += ok; assert ok, (y, x)
print('D: paw w,p,v,q followed by y,x:', cnt[1], 'of', cnt[0], 'orders flexible')
# the relaxed paw itself: arm at 1^+ arbitrary
rel = lambda st, w: st == (1, 1) or all((z > st[0]) if st[1] > 0 else (z < st[0]) for z in w[1:])
assert E.order_flexible(4, PE, rel)[0] and not E.order_flexible(4, PE)[0]; print('D: relaxed paw flexible, paw order not flexible')

# ------------------------------------------------------------------ E
c_ = 0
for k in (2, 3):
    for r in range(1, 4):
        for eb in itertools.combinations(list(itertools.combinations(range(k), 2)), r):
            for v in range(k):
                if not E.order_flexible(k + 1, list(eb) + [(v, k)])[0]: continue
                ed = list(eb) + [(k, k + 1), (k, k + 2), (k + 1, k + 2), (v, k + 1)]
                assert E.order_flexible(k + 3, ed)[0], (eb, v); c_ += 1
print('E: bridge to a triangle in the order B,d,b,c:', c_, 'cases with |B| = 2, 3 flexible')
assert E.order_flexible(6, [(0, 1), (0, 4), (1, 4), (2, 3), (2, 5), (3, 5), (1, 3)])[0]; print('E: two triangles, order l,v,d,b,r,c flexible')
