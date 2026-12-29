"""Completeness: all pairs (G,x), G 2-connected on six vertices, x eligible, G-x with a cut vertex, up to isomorphism.
Each pair is matched, independently of the text's labelling, with the case of the proof of fincut:reduction."""
import itertools
from collections import Counter, defaultdict

V = 'abcde'
SHAPES = {   # name -> edges of H in the labelling of the text
 'path': 'ab bc cd de', 'fork': 'ab bc cd ce', 'star': 'ab ac ad ae',
 'cricket': 'ab ac bc ad ae', 'bull': 'ab ac bc ad be', 'tail': 'ab ac bc ad de',
 'square+leaf': 'ab bc cd da ae', 'butterfly': 'ab ac bc ad ae de',
 'diamond+leaf at low': 'ab ac ad bc bd ce', 'diamond+leaf at high': 'ab ac ad bc bd ae',
 'clique+leaf': 'ab ac ad bc bd cd ae'}
SHAPES = {k: frozenset(frozenset(e) for e in v.split()) for k, v in SHAPES.items()}

def conn(vs, E):
    vs = set(vs)
    if not vs: return True
    st = [next(iter(vs))]; seen = set(st)
    while st:
        v = st.pop()
        for w in vs - seen:
            if frozenset((v, w)) in E: seen.add(w); st.append(w)
    return seen == vs
def nb(v, E): return {next(iter(e - {v})) for e in E if v in e}
def ren(E, p): return frozenset(frozenset(p[v] for v in e) for e in E)
def tree(vs, E): return conn(vs, E) and sum(e <= set(vs) for e in E) == len(vs) - 1

def shape(E):
    for name, F in SHAPES.items():
        if len(F) == len(E):
            for q in itertools.permutations(V):
                p = dict(zip(V, q))
                if ren(E, p) == F: return name, p
def all_pairs():
    """canonical representatives (E(H), X) found from scratch over all graphs H on five labelled vertices"""
    P = list(itertools.permutations(V)); allE = [frozenset(e) for e in itertools.combinations(V, 2)]
    reps = {}
    for code in range(1 << 10):
        E = frozenset(e for i, e in enumerate(allE) if code >> i & 1)
        if not conn(V, E) or all(conn(set(V) - {v}, E) for v in V): continue       # H connected with a cut vertex
        for r in range(1, 5):                                                     # x has a non-neighbour
            for X in itertools.combinations(V, r):
                G = E | {frozenset(('x', v)) for v in X}
                if not all(conn(set(V + 'x') - {v}, G) for v in V + 'x'): continue  # G 2-connected
                key = min((sorted(map(sorted, ren(E, p))), sorted(p[v] for v in X))
                          for p in (dict(zip(V, q)) for q in P))
                reps[repr(key)] = (E, frozenset(X))
    return list(reps.values())

def pair_test(E, X):
    """all (y,z) that satisfy the hypotheses of fincut:pairtest"""
    out = []
    for y in X:
        T = set(V) - {y}
        if not tree(T, E) or not (nb(y, E) - X): continue
        for z in T:
            if len(nb(z, E) & T) == 1 and ((z in X) != (z in nb(y, E))): out.append((y, z))
    return out
RES = {'T': ('path', 'abde'), 'S': ('bull', 'abde'), 'P': ('tail', 'abce'), 'B': ('butterfly', 'bcde'),
       'D': ('diamond+leaf at high', 'acde'), 'K': ('clique+leaf', 'bcde')}
def autos(F): return [dict(zip(V, q)) for q in itertools.permutations(V) if ren(F, dict(zip(V, q))) == F]

if __name__ == '__main__':
    pairs = all_pairs(); tab = defaultdict(Counter); lst = defaultdict(list)
    for E, X in pairs:
        name, p = shape(E); F = SHAPES[name]
        imgs = {frozenset(a[p[v]] for v in X) for a in autos(F)}
        res = [k for k, (n, Y) in RES.items() if n == name and frozenset(Y) in imgs]
        if res: c = res[0]
        elif pair_test(E, X): c = 'pair test'
        else: c = 'other'
        tab[name][c] += 1; lst[name].append((''.join(min(sorted(sorted(i)) for i in imgs)), c))
    print('pairs', len(pairs)); 
    for n in SHAPES: print(n, sum(tab[n].values()), dict(tab[n]), sorted(lst[n]))
