"""Enumerate all pairs (G,x), G 2-connected of order six, x eligible, up to isomorphism; sort them by the
subsection that treats them, and match the pairs of the subsection fin:degree with its cases."""
from itertools import combinations, permutations
from collections import Counter, defaultdict
V = range(5)                      # H = G - x on 0..4, x is given by its neighbourhood X
ALL = list(combinations(V, 2))

def conn(vs, E):
    vs = set(vs)
    if not vs: return True
    st = [next(iter(vs))]; seen = set(st)
    while st:
        v = st.pop()
        for a, b in E:
            for p, q in ((a, b), (b, a)):
                if p == v and q in vs and q not in seen: seen.add(q); st.append(q)
    return seen == vs

def twoconn(vs, E):
    return conn(vs, E) and all(conn(set(vs) - {v}, E) for v in vs)

PERMS = list(permutations(V))
def canon(E, X):
    return min((tuple(sorted(tuple(sorted((p[a], p[b]))) for a, b in E)), tuple(sorted(p[v] for v in X))) for p in PERMS)

def nb(E, v): return {a + b - v for a, b in E if v in (a, b)}

def qtype(E, y, z, t):
    """type of the ordered triple: isomorphism type of Q=H-y with the ordered pair (z,t)"""
    Q = [v for v in V if v != y]; EQ = [e for e in E if y not in e]
    deg = {v: len(nb(EQ, v)) for v in Q}
    seq = tuple(sorted(deg.values())); adj = z in nb(EQ, t)
    if len(EQ) == 3:
        assert seq == (1, 1, 2, 2) and deg[z] == deg[t] == 1; return 'path'
    if seq == (1, 2, 2, 3):
        assert {deg[z], deg[t]} == {1, 2}
        return 'paw-leaf-first' if deg[z] == 1 else 'paw-leaf-second'
    if len(EQ) == 4: return 'square-adjacent' if adj else 'square-opposite'
    if len(EQ) == 5: return {(2, 3): 'diamond03', (3, 2): 'diamond13', (2, 2): 'diamond01', (3, 3): 'high'}[deg[z], deg[t]]
    return 'clique'

def pairs():
    seen = {}
    for m in range(4, 11):
        for E in combinations(ALL, m):
            if not conn(V, E): continue
            for k in range(2, 5):
                for X in combinations(V, k):
                    if not twoconn(range(6), list(E) + [(v, 5) for v in X]): continue
                    c = canon(E, X)
                    if c not in seen: seen[c] = 1
    return sorted(seen, key=lambda c: (len(c[0]), c))

def violations(E, X):
    return [(y, z, (nb(E, y) - {z}).pop()) for y in X if len(nb(E, y)) == 2 for z in nb(E, y) if z not in X]

def highcase(E, X, y, z, t):
    I = set(V) - {z, t}
    if t in X: return 'high-star' if not I <= set(X) else 'high-full'
    return 'high-K33-2' if len(X) == 2 else 'high-K33-3'

def classify():
    out = defaultdict(list)
    for E, X in pairs():
        if not twoconn(V, E): out['fin:cut'].append((E, X)); continue
        if len(E) == 10: out['complete'].append((E, X)); continue
        viol = violations(E, X)
        if not viol: out['later'].append((E, X)); continue
        cs = set()
        for y, z, t in viol:
            q = qtype(E, y, z, t)
            cs.add(highcase(E, X, y, z, t) if q == 'high' else q)
        out['fin:degree'].append((E, X, cs))
    return out

if __name__ == '__main__':
    o = classify()
    print({k: len(v) for k, v in o.items()}, 'total', sum(map(len, o.values())))
    # independent count: labelled 2-connected graphs on 0..5 with 0 eligible = sum of 5!/|Aut(G,x)| over the types
    lab = 0; A6 = list(combinations(range(6), 2))
    for code in range(1 << 15):
        E6 = [A6[i] for i in range(15) if code >> i & 1]
        if sum(0 in e for e in E6) < 5 and len(E6) > 5 and twoconn(range(6), E6): lab += 1
    orb = 0
    for L in o.values():
        for E, X, *_ in L:
            orb += 120 // sum(all(tuple(sorted((p[a], p[b]))) in E for a, b in E) and {p[v] for v in X} == set(X) for p in PERMS)
    print('labelled count %d, sum over types %d' % (lab, orb)); assert lab == orb
    c = Counter()
    for E, X, cs in o['fin:degree']:
        comp = [e for e in ALL if e not in E]
        print('H edges', len(E), ''.join('%d%d ' % e for e in E), '| complement', ''.join('%d%d ' % e for e in comp), '| X', X, '|', sorted(cs))
        for q in cs: c[q] += 1
    print(c)
