"""Reads the completion tables (rows A1-A4, B1-B5, C1-C4) from the saved tex file, builds the schemes they
describe for every contact pattern with at most 7 contacts, and compares with schemes.py.  Also checks the
columns of pairs, the edge table of rows C1-C3, and the statements of Lemma pair:relaxed."""
import re, os, itertools
from schemes import *
from check_pair import new_edges
T = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../parts/06_pair.tex')).read()
rows, edges = {}, {}
for l, d, body in re.findall(r'^\$\\mathrm ([ABC])_(\d)\$ & (.*?)\\\\', T, re.M):
    cells = [x.strip().replace('$', '').replace('\\,', ' ').replace('\\ ', ' ') for x in body.split('&')]
    (edges if len(cells) == 3 else rows)[l + d] = cells
assert len(rows) == 13 and len(edges) == 3, (rows, edges)
HEAD = {'A': 'F C i a+', 'B': 'F C i a+', 'C': 'P h i a+'}
def head(r): return ('E F h i a+' if r == 'C4' else HEAD[r[0]]).split()
for r, cells in edges.items():
    w = dict(zip(head(r), rows[r]))
    for col, e in zip(cells, ('ai', 'bi', 'ab')):
        want = sorted(k for k, u in w.items() if e in u or e[::-1] in u)
        got = sorted(x.strip().replace('^+', '') + ('+' if x.strip()[0] == 'a' else '') for x in col.split(','))
        assert want == got, (r, e, want, got)
def pairs(txt):
    p = re.findall(r"[A-Za-z]'?(?:\^\+)?", txt); assert len(p) == 2, txt; return p
def build(r, n, con, waiting, h, i):
    """waiting: name -> (start, word, clean)"""
    a, b = n, n + 1; L = {'a': a, 'b': b, 'i': i, 'h': h}; W = {}
    name = {'a^+': (a, 1), 'b^+': (b, 1), 'i^+': (i, 1), 'h^+': (h, 1), "F'": waiting.get('F', (None,))[0]}
    for k, u in zip(head(r), rows[r]):
        w = tuple(L[x] for x in u)
        if k in waiting:
            s, v = waiting[k][:2]; assert v[-1] == w[0]; W[s] = v + w[1:]; name[k] = s
        else:
            s = {'i': (i, 1), 'h': (h, 1), 'a+': (a, 1)}[k]; assert w[0] == s[0]; W[s] = w
    W[(b, 1)] = (b,)
    for v, txt in ((a, rows[r][-2]), (b, rows[r][-1])):
        assert {name[x] for x in pairs(txt)} == {s for s, w in W.items() if w[-1] == v}, (r, txt)
    return W
tot = fd = 0
for m in range(1, 8):
    for pat in itertools.product('abc', repeat=m):
        con = dict(enumerate(pat)); o = list(range(m))
        if not (hyp_i(con) or hyp_ii(con)): continue
        a, b = m, m + 1; S = pair_schemes(m, con); allW = S['open'] + S['closed'] + S['obstr']; got = []; i = o[-1]
        def mk(sw, r, names, h=None):
            W = dict(sw.done); W.update(build(r, m, con, {k: sw.at[j] for k, j in names.items()}, h, i)); got.append(W)
        if hyp_i(con):
            j = a if pat[-1] == 'a' else b; k = a + b - j
            sw = Sweep(a, b); run_sweep(sw, con, o[:-1], False, pat[-1])
            use = ['A1', 'A2', 'A3', 'A4'] if j == a else ['B1', 'B2', 'B3'] + (['B4'] if sw.clean(b) else [])
            for r in use: mk(sw, r, {'F': j, 'C': k})
            if j == b and not sw.clean(b):
                r0 = max(t for t in o[:-1] if pat[t] != 'c') + 1
                t = Sweep(a, b); run_sweep(t, con, o[:r0], False, 'x')
                for c in o[r0:-1]: t.common(c, a)
                mk(t, 'B5', {'F': a, 'C': b})
        else:
            sw = Sweep(a, b); run_sweep(sw, con, o[:-1], False, 'x')
            for r in ('C1', 'C2', 'C3'):
                W = dict(sw.done); w = build(r, m, con, {'P': sw.at[a]}, o[-2], i); W.update(w); got.append(W)
            W4 = S['obstr'][0]                    # the partial scheme is taken from schemes.py, the row from the tex
            F = next(s for s, w in W4.items() if w[-1] == a and s != (i, 1))
            E = next(s for s, w in W4.items() if w[-1] == o[-2])
            W = {s: w for s, w in W4.items() if w[-1] < o[-2]}
            W.update(build('C4', m, con, {'E': (E, W4[E][:-1]), 'F': (F, W4[F][:-2])}, o[-2], i)); got.append(W)
        key = lambda L: sorted(sorted(W.items()) for W in L)
        assert key(got) == key(allW), (pat, got, allW); tot += len(got)
        # Lemma pair:relaxed
        last = pat[-1]; prev = max((t for t in o[:-1] if pat[t] != 'c'), default=-1)
        if last == 'a': final = {i}
        elif last == 'b': final = set(range(prev + 1, m))
        else:
            h = o[-2]; prev = max(t for t in o[:-2] if pat[t] != 'c'); final = set(range(prev + 1, m))
        for c in o:
            ws = {(s, w) for W in allW for s, w in W.items() if w[-1] == c}
            for s, w in ws:
                assert s in ((a, -1), (b, -1)) or s[0] < c and s[1] == 1
                assert all(v < c for v in w[:-1] if v < m)
            if c == 0: assert all(s[0] >= m for s, w in ws)
            if c not in final:
                assert len(ws) == 1, (pat, c, ws)
                if pat[c] == 'b' and set(pat[:c]) <= {'a'}: assert ws == {((b, -1), (b, c))}
                if pat[c] == 'a' and set(pat[:c]) <= {'b'}: assert ws == {((a, -1), (a, c))}
            fd += len(ws)
print('tables of the tex file: schemes rebuilt and equal to the checked ones', tot, '; feeding words checked', fd)
