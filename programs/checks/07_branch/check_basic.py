"""Excluded-pair lemma, triangle with leaf, leaf lemma, bridge lemma, exposing lemma, unit constructions, order four."""
import random, re, time
from itertools import combinations, permutations, product
from units import *
from pathlib import Path
rnd = random.Random(1)
fail = []
def report(name, n, bad): print("%-58s %7d instances, %d failures" % (name, n, len(bad))); fail.extend(bad); [print("   FAIL", b) for b in bad[:3]]
TEX = (Path(__file__).resolve().parents[2] / 'parts' / '07_branch.tex')
def key(A): return frozenset(frozenset(t) for t in A.items())

# --- lem:conditional
n = 0; bad = []
for s1, s2 in ((4, 2), (4, 4), (6, 2), (6, 4)):
    P1 = [('1', i) for i in range(s1)]; P2 = [('2', i) for i in range(s2)]
    m1 = list(ec.all_matchings(P1)); m2 = list(ec.all_matchings(P2)); Ms = list(ec.all_matchings(P1 + P2))
    i, d = P1[0], P1[1]
    fams1 = [f for r in range(1, 4) for f in combinations(m1, r)] if s1 == 4 else [rnd.sample(m1, rnd.randint(2, 9)) for _ in range(400)]
    fams1 = [f for f in fams1 if all(any(ec.closes(A, M) for A in f) for M in m1 if M[i] != d)]
    fams2 = [f for r in range(1, len(m2) + 1) for f in combinations(m2, r) if all(any(ec.closes(A, M) for A in f) for M in m2)]
    if s1 == 6: fams1 = fams1[:40]
    for f1 in fams1:
        for f2 in fams2:
            for M in Ms:
                if M[d][0] == '2' and any(M[p][0] == '2' for p in P1[2:]):
                    n += 1
                    if not any(ec.closes({**A, **B}, M) for A in f1 for B in f2): bad.append((f1, f2, M))
report("lem:conditional", n, bad)

# --- triangle with an artificial leaf: order z,c,a,b = 0,1,2,3
tri = [(0, 1), (1, 2), (1, 3), (2, 3)]
mats = [ec.terminal_matching(s) for s in ec.all_systems(4, tri)]
lost = [M for M in ec.all_matchings(ec.starts(4)) if not any(ec.closes(A, M) for A in mats)]
print("triangle with leaf, unanswered matchings of the full set of systems:", len(lost), "all contain c+z+:", all(M[0, 1] == (1, 1) for M in lost))
def sysm(words): return {st: tuple(w) for st, w in zip(ec.starts(4), words)}
z, c, a, b = 0, 1, 2, 3
fam = []
for ext in range(3):
    U = [[c], [a, c], [b, a, c]]; U[ext] = U[ext] + [z]
    for V in ([[z, c, b], [c, b, a]], [[z, c, b, a], [c, b]]):
        fam.append(sysm([[z], V[0], U[0], V[1], U[1], [a], U[2], [b]]))
for ext in range(2):
    U = [[c], [a, c]]; U[ext] = U[ext] + [z]
    fam.append(sysm([[z], [z, c, b, a], U[0], [c], U[1], [a, b], [b, c, a], [b]]))
errs = [e for s in fam for e in ec.system_errors(4, tri, s)]
fm = [ec.terminal_matching(s) for s in fam]
bad = errs + [M for M in ec.all_matchings(ec.starts(4)) if M[0, 1] != (1, 1) and not any(ec.closes(A, M) for A in fm)]
report("branch:triangle-leaf, the 8 displayed systems", 90, bad)

# --- order four
F = ec.starts(4); nm = dict(zip('abcdefgh', F))
G = {'Square': ([(0,1),(1,2),(2,3),(0,3)], 'ac'), 'Paw': ([(0,2),(1,2),(1,3),(2,3)], 'ag'),
     'Diamond': ([(0,1),(0,2),(1,2),(1,3),(2,3)], 'ce')}
rows = {}
tex = TEX.read_text() if TEX.exists() else ''
if r'\tabletitle{branch:t-four}' in tex:
    cur = None
    for line in tex.split(r'\tabletitle{branch:t-four}')[1].split(r'\bottomrule')[0].splitlines():
        cells = [x.strip() for x in line.replace(r'\\', '').split('&')]
        if len(cells) != 9: continue
        if cells[0]: cur = cells[0]
        w = [re.findall(r'\\txt\{(\d+)\}', x) for x in cells[2:8]]
        if all(w): rows.setdefault(cur, []).append((['0'] + [x[0] for x in w] + ['3'], re.findall(r'\b[a-h]{2}\b', cells[8])))
nrow = 0; bad = []
rel = lambda st, w: st == (1, 1) or all((y > st[0]) if st[1] > 0 else (y < st[0]) for y in w[1:])
for g, rs in rows.items():
    E = G['Paw' if g.startswith('Relaxed') else g][0]
    for ws, prs in rs:
        nrow += 1; s = {st: tuple(map(int, w)) for st, w in zip(F, ws)}
        bad += [(g, ws, e) for e in ec.system_errors(4, E, s, rel if g.startswith('Relaxed') else None)]
        if key(ec.terminal_matching(s)) != frozenset(frozenset((nm[p[0]], nm[p[1]])) for p in prs): bad.append((g, ws, prs))
report("lem:four, rows of the table (from the tex file)", nrow, bad)
bad = []; n = 0
if rows:
    T = {g: [ec.terminal_matching({st: tuple(map(int, w)) for st, w in zip(F, ws)}) for ws, _ in rs] for g, rs in rows.items()}
    for g, (E, ex) in G.items():
        for M in ec.all_matchings(F):
            if M[nm[ex[0]]] != nm[ex[1]]:
                n += 1
                if not any(ec.closes(A, M) for A in T[g]): bad.append((g, M))
    for M in ec.all_matchings(F):
        n += 1
        if not any(ec.closes(A, M) for A in T['Paw'] + T['Relaxed paw']): bad.append(('relaxed', M))
report("lem:four, exterior matchings against the table", n, bad)
for g, (E, ex) in G.items(): print("   order of the %s itself flexible (all systems): %s" % (g, ec.order_flexible(4, E)[0]))

# --- lem:bridge: every pair of ordered sides with a leaf
def graphs(m):
    al = list(combinations(range(m), 2))
    for c in range(2 ** len(al)): yield [e for i, e in enumerate(al) if c >> i & 1]
def missed(n, E):
    ms = [ec.terminal_matching(s) for s in ec.all_systems(n, E)]
    return [M for M in ec.all_matchings(ec.starts(n)) if not any(ec.closes(A, M) for A in ms)]
sides = []   # (number of real vertices, position of leaf, position of attachment, edges, excluded pair or None)
for m in (2, 3, 4):
    for E in graphs(m):
        for t in range(m):
            for pos in range(m + 1):
                up = lambda x: x + (x >= pos)
                E2 = [(up(p), up(q)) for p, q in E] + [(pos, up(t))]
                if m == 4 and (len(E) < 3 or rnd.random() > .5): continue
                L = missed(m + 1, E2); sg = [(pos, 1), (pos, -1)]
                if not L: sides.append((m, pos, up(t), E2, None))
                else:
                    for dd in sg:
                        i = L[0][dd]
                        if i not in sg and all(M[dd] == i for M in L): sides.append((m, pos, up(t), E2, (i, dd))); break
print("sides with a leaf: %d flexible, %d flexible up to one excluded pair at the leaf" % (sum(s[4] is None for s in sides), sum(s[4] is not None for s in sides)))
def flex_orders(L):
    return flexible_many([(ec.starts(n), [ec.terminal_matching(s) for s in ec.all_systems(n, E)]) for n, E in L])
def flex_bin(n, E):
    r = subprocess.run([os.path.join(HERE, '..', 'flex'), 'one', str(n)] + ["%d%d" % tuple(sorted(e)) for e in E], text=True, capture_output=True).stdout
    return 'flexible 1' in r
n = 0; bad = []; t0 = time.time()
for (m1, z, u, E1, x1) in sides:
    if z not in (0, m1): continue
    for (m2, w, vv, E2, x2) in sides:
        if x1 and x2: continue
        if m1 + m2 > 6 or (m1 + m2 == 6 and rnd.random() > .8): continue
        # orient the first order so that z is last if w < v and first otherwise, then substitute for w
        o1 = [x for x in range(m1 + 1) if x != z]; want_last = w < vv
        if (z == m1) != want_last: o1.reverse()
        order = []
        for y in range(m2 + 1): order += [('D', x) for x in o1] if y == w else [('B', y)]
        r = {x: i for i, x in enumerate(order)}
        E = [(r['D', p], r['D', q]) for p, q in E1 if z not in (p, q)] + [(r['B', p], r['B', q]) for p, q in E2 if w not in (p, q)] + [(r['D', u], r['B', vv])]
        n += 1
        if not flex_bin(m1 + m2, E): bad.append((E, x1, x2))
report("lem:bridge (%.0fs)" % (time.time() - t0), n, bad)

# --- lem:expose, on full and on random subsets of double unit systems
n = 0; bad = []; inst = []
for d in (1, 2, 3, 4):
    for E in ordered_D(d):
        if d == 4 and rnd.random() > .1: continue
        S = unit_systems(d, E, 2)
        for rep in range(4):
            T = S if rep == 0 else [U for U in S if rnd.random() < .5]
            if T: inst.append((E, T))
f1 = flexible_many([(sorted(strong_matching(T[0]), key=str), [strong_matching(U) for U in T]) for E, T in inst])
f2 = flexible_many([(sorted(linked_matchings(T[0], 2)[0], key=str), [A for U in T for A in linked_matchings(U, 2)]) for E, T in inst])
report("lem:expose (strong double => fully linked)", sum(f1), [E for (E, T), p, q in zip(inst, f1, f2) if p and not q])

# --- flexible orders give units: explicit construction
n = 0; bad = []; inst = []; tag = []
for d in (1, 2, 3, 4):
    for E in ordered_D(d):
        if d == 4 and rnd.random() > .1: continue
        inner = [(x - 1, y - 1) for x, y in E if x]
        S = list(ec.all_systems(d, inner))
        if not S or not ec.family_flexible([ec.terminal_matching(s) for s in S], ec.starts(d))[0]: continue
        nb = sorted((y for x, y in E if x == 0), reverse=True)
        splits = [[nb]] + [[[x for i, x in enumerate(nb) if c >> i & 1], [x for i, x in enumerate(nb) if not c >> i & 1]] for c in range(1, 2 ** len(nb) - 1)]
        for lists in splits:
            us = []
            for s in S:
                old = {(x + 1, sg): tuple(y + 1 for y in w) for (x, sg), w in s.items()}; U = dict(old)
                for j, l in enumerate(lists):
                    U['F', j] = (0,) + old[l[0], -1]
                    for p, q in zip(l, l[1:]): U[p, -1] = (p, 0) + old[q, -1]
                    U[l[-1], -1] = (l[-1], 0)
                us.append(U)
            allU = {tuple(sorted(U.items(), key=str)) for U in unit_systems(d, E, len(lists))}
            n += 1
            if any(tuple(sorted(U.items(), key=str)) not in allU for U in us): bad.append((E, lists, 'invalid'))
            m = [fixed_matching(U) for U in us]; inst.append((sorted(m[0], key=str), m)); tag.append((E, lists))
bad += [t for t, f in zip(tag, flexible_many(inst)) if not f]
report("branch:flexible-unit (single and double)", n, bad)
E = [(0, 1), (0, 2), (1, 2)]
bare = [{(1, 1): (1,), (2, 1): (2,), (1, -1): (1, 0), (2, -1): (2, 0), ('F', i): (0, 2, 1), ('F', 1 - i): (0, 1, 2)} for i in (0, 1)]
allU = unit_systems(2, E, 2)
report("bare double", 1, [] if all(U in allU for U in bare) and flexible_many([(list(fixed_matching(bare[0])), [fixed_matching(U) for U in bare])])[0] else ['bare'])
print("TOTAL FAILURES", len(fail))
