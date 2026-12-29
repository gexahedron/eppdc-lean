"""Checks (1) and (2) for parts/10_finite_e.tex: parse all tables from the saved file; verify (B1)-(B3), the heading
lines and the targets claimed in the text; run the written case distinction on all 10395 exterior matchings."""
import os, re, sys
from collections import Counter
from itertools import combinations
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE + '/..')
from eppdc_check import system_errors, all_matchings, closes, terminal_matching, starts
TEX = open(HERE + '/../../parts/10_finite_e.tex').read()
S = lambda n: (int(n[1]), -1 if n[0] == 'L' else 1)
W = lambda t: tuple(map(int, t))

def tabular(label):
    t = TEX[TEX.index('\\tabletitle{%s}' % label):]
    t = t[t.index('\\toprule') + 8:t.index('\\bottomrule')].replace('\n', ' ')
    return [r.strip() for r in re.split(r'\\\\', t) if r.strip()]
name = lambda s: re.search(r'([MJ])_\{(\d+)\}', s).expand(r'\1\2')
txt = lambda s: re.findall(r'\\txt\{([^}]*)\}', s)

ORD = {}
for r in tabular('fintab:tab-orders'):
    c = r.split('&')
    if len(c) != 8 or 'txt' not in r: continue
    for k in (0, 4):
        nm = name(c[k]); m0, mh = txt(c[k + 1])[0].split(), txt(c[k + 2])[0].split()
        N = {int(d) for d in re.findall(r'\d', c[k + 3])}
        assert all(e[0] == '0' for e in m0) and all(e[0] != '0' for e in mh)
        assert N == {i for i in range(1, 6) if '0%d' % i not in m0}, nm
        ORD[nm] = [e for e in combinations(range(6), 2) if '%d%d' % e not in m0 + mh]
        if nm[0] == 'M':                      # M_ij: i neighbours of 0, j of them ends of the missing edge
            assert len(mh) == 1 and len(N) == int(nm[1]) and len(N & set(W(mh[0]))) == int(nm[2]), nm
        else:
            b, = set(W(mh[0])) & set(W(mh[1])); ac = set(W(mh[0] + mh[1])) - {b}; uv = set(range(1, 6)) - ac - {b}
            assert (len(N & {b}), len(N & ac), len(N & uv)) == {'J1': (0, 0, 2), 'J2': (0, 2, 2), 'J3': (1, 0, 2),
                                                               'J4': (1, 1, 2)}[nm], nm
            m = re.search(r'(\d),\\ \\\{(\d),(\d)\\\},\\ \\\{(\d),(\d)\\\}\\quad\\text\{for \}J_%s' % nm[1], TEX)
            assert int(m[1]) == b and {int(m[2]), int(m[3])} == ac and {int(m[4]), int(m[5])} == uv, nm
assert len(ORD) == 12

NINE = {}
for r in tabular('fintab:tab-nine'):
    c = r.split('&')
    if 'txt' not in r: continue
    d = dict(sigma=re.search(r'L_\d', c[1])[0].replace('_', ''), I=(txt(c[2])[0], c[3].strip('$ ').replace('_', '')),
             II=(txt(c[4])[0], c[5].strip('$ ').replace('_', '')), other={})
    m = re.search(r'(L_\d)=\\txt\{(\d+)\}', c[6])
    if m: d['other'][m[1].replace('_', '')] = m[2]
    d['R2'] = None if 'multicolumn' in r else dict(X=txt(c[7])[0], Y=txt(c[8])[0])
    NINE[name(c[0])] = d
assert len(NINE) == 9

def blocks(nm):
    """list of dicts: title, pairs (4 lists), once, never, cols, rows, star"""
    raw = TEX[TEX.index('\\tabletitle{fintab:tab-%s}' % nm):]
    raw = raw[raw.index('\\toprule') + 8:raw.index('\\bottomrule')].replace('\n', ' ')
    parts = raw.split('\\midrule'); head = [h.strip('$ ').replace('_', '') for h in parts[0].replace('\\\\', '').split('&')]
    k = len(head) // 2; assert head[:k] == head[k:]; cols = head[:k]; out = []
    for p in parts[1:]:
        ls = [re.sub(r'\\c?midrule(\([^)]*\))?\{[^}]*\}', '', l).strip() for l in p.split('\\\\')]; ls = [l for l in ls if l]
        assert len(ls) == 7, ls
        two = []
        for l in ls[:3]:
            m = re.match(r'\\multicolumn\{\d\}\{@\{\}l@\{\\hspace\{1.2em\}\}\}\{(.*)\} &\\multicolumn\{\d\}\{@\{\}l@\{\}\}\{(.*)\}$', l)
            two.append((m[1], m[2]))
        rows = [re.sub(r'\\cmidrule\S*', '', l).split('&') for l in ls[3:]]
        for j in (0, 1):
            P = re.findall(r'(\w\w)\\,\((.*?)\\mid (.*?)\)', two[1][j]); assert len(P) == 2
            pr = []
            for q, u, v in P:
                for z in (u, v): pr.append([frozenset(x) for x in [q] + z.strip().split('\\,')])
            es = re.match(r'once \\txt\{([^}]*)\}(?:; never \\txt\{([^}]*)\})?$', two[2][j])
            out.append(dict(title=two[0][j], pairs=pr, common=[frozenset(q) for q, _, _ in P], once=es[1].split(),
                            never=(es[2] or '').split(), cols=cols, star=['*' in ' '.join(r[j * k:(j + 1) * k]) for r in rows],
                            rows=[[txt(x)[0] for x in r[j * k:(j + 1) * k]] for r in rows]))
    return out

def count(words):
    return Counter('%d%d' % tuple(sorted(p)) for w in words for p in zip(W(w), W(w)[1:]))
nrows = nsys = 0
def check_rows(nm, B, fixed, ports, sup, uppers):
    """returns, per row, the list of systems (one per upper choice); checks B1, B2, B3 and the format."""
    global nrows, nsys
    E = ['%d%d' % e for e in ORD[nm]]; res = []
    a, b = B['common']; assert len(a & b) == 1 and set(B['pairs'][0]) != set(B['pairs'][1]) and set(B['pairs'][2]) != set(B['pairs'][3])
    for i, row in enumerate(B['rows']):
        fx = dict(fixed); once, never = B['once'], B['never']
        if B['star'][i]:
            assert nm == 'M41' and fx['R2'] == '234' and 'the word of $R_2$ is\n\\txt{24} in place of \\txt{234}' in TEX
            fx['R2'] = '24'; never = []; once = re.search(r'words of this row use\n\\txt\{([^}]*)\} once', TEX)[1].split()
        dis = count(row)
        for e in E: assert dis[e] == (1 if e in once else 0 if e in never else 2), (nm, B['title'], i, e)
        assert set(dis) <= set(E) and set(once + never) <= set(E); lst = []
        for up in uppers:
            full = {**fx, **up, **dict(zip(B['cols'], row))}
            fc = count([v for k, v in full.items() if k not in B['cols']])
            assert fc == Counter({**{e: 1 for e in once}, **{e: 2 for e in never}}), (nm, B['title'], i, fc)
            s = {S(k): W(v) for k, v in full.items()}
            er = system_errors(6, ORD[nm], s); assert not er, (nm, B['title'], i, er); nsys += 1; lst.append(s)
            by = {}
            for l, p in ports(full).items(): by.setdefault(s[S(p)][-1], set()).add(l)
            assert {frozenset(x) for x in sup(by)} == set(B['pairs'][i]) and len(B['pairs'][i]) == 3, (nm, B['title'], i, by)
        res.append(lst); nrows += 1
    return res

# ---- operations on the current matching ----
def suppress(M, p, q):
    assert M[p] != q; M = dict(M); u, v = M.pop(p), M.pop(q); M[u] = v; M[v] = u; return M
def identify(M, s, p, q):
    assert M[p] == q and s[p][-1] != s[q][-1]; M = dict(M); del M[p], M[q]; return M
UP = [dict(R3='345', R4='4'), dict(R3='34', R4='45')]
MS = list(all_matchings(starts(6))); assert len(MS) == 10395
def finish(M, B, sysrow, ports, u, use):
    """rows of the block that close the six-port matching; the first of them must close the original matching"""
    inv = {S(p): l for l, p in ports.items()}
    assert set(M) <= set(inv) and len(M) == 6
    for i in range(4):
        if not any(frozenset((inv[p], inv[M[p]])) in B['pairs'][i] for p in M):
            use[B['title']] += 1; return sysrow[i][u]
    raise AssertionError('no row')

def nine(nm):
    d = NINE[nm]; bl = {b['title']: b for b in blocks(nm)}; assert len(bl) == 4; data = {}; use = Counter()
    for I in ('I', 'II'):
        for X in 'XY':
            B = bl['$\\mathrm{%s}\\,\\st %s$' % (I, X)]; w, partner = d[I]
            fx = dict(L0='0', L1='1', R5='5', **d['other']); fx[d['sigma']] = w
            if d['R2']: fx['R2'] = d['R2'][X]
            pt = dict(c='R0', d='R1', e='L4', f='L5')
            if nm == 'M32': pt['a'] = 'L0'; pt['b'] = ({'L1', 'L2'} - {partner}).pop()
            else: pt['a'] = ({'L0', 'L1'} - {partner}).pop(); pt['b'] = 'L2' if nm == 'J3' else 'L3'
            wt = int(w[-1])
            def sup(by, X=X, wt=wt):
                if X == 'X': assert set(by) == {0, 1, 2, 3} - {wt} and all(len(v) == 2 for v in by.values()); return by.values()
                assert set(by) == {0, 1, 2, 3, 4} - {wt} and len(by[3]) == len(by[4]) == 1
                return [by[v] for v in by if v < 3] + [by[3] | by[4]]
            rows = check_rows(nm, B, fx, lambda full: pt, sup, UP)
            for r in rows:
                for u, s in enumerate(r):
                    assert s[S(partner)][-1] == wt and s[S('R2')][-1] == (4 if X == 'X' else 3)
                    assert (s[S('R3')][-1], s[S('R4')][-1]) == ((5, 4), (4, 5))[u] and s[S('R5')] == (5,)
            data[I, X] = (B, rows, pt, partner)
    for M0 in MS:
        I = 'I' if M0[S(d['sigma'])] != S(d['I'][1]) else 'II'
        M = suppress(M0, S(d['sigma']), S(d[I][1]))
        u = 0 if M[S('R5')] != S('R3') else 1; T = ('R4', 'R3')[u]; M = suppress(M, S('R5'), S(('R3', 'R4')[u]))
        X = 'X' if M[S(T)] != S('R2') else 'Y'; B, rows, pt, _ = data[I, X]
        M = suppress(M, S(T), S('R2')) if X == 'X' else identify(M, rows[0][u], S(T), S('R2'))
        assert closes(terminal_matching(finish(M, B, rows, pt, u, use)), M0), (nm, M0)
    return use

RULE = {('M21', 'I', 'X'): ('ae', 'af'), ('M21', 'II', 'X'): ('ab', 'ae'), ('M21', 'I', 'Y'): ('af', 'ae'),
        ('M21', 'II', 'Y'): ('ab', None), ('J1', 'I', ''): ('af', 'ae'), ('J1', 'II', ''): ('ab', None)}
def eight(nm):
    bl = {b['title']: b for b in blocks(nm)}; data = {}; use = Counter(); tot = 0
    L2 = {'I': ('21', 'L1', 'L0'), 'II': ('210', 'L0', 'L1')}          # word, partner, a
    R2 = {'X': ('2345', 'R5', 'R4'), 'Y': ('254', 'R4', 'R5')}         # word, partner, h
    for (n, I, X), opts in RULE.items():
        if n != nm: continue
        for w in opts:
            t = '$\\mathrm{%s}%s$, %s' % (I, '\\,\\st ' + X if X else '', 'suppress $%s$' % w if w else 'identify $1$ and $2$')
            B = bl[t]; tot += 1; fx = dict(L0='0', L1='1', R5='5', L2=L2[I][0])
            if nm == 'M21': fx.update(R3='3', R4='4', R2=R2[X][0]); ups = [{}]
            else: fx['R2'] = '23'; ups = UP
            def ports(full, I=I, X=X):
                g, h = ('R3', R2[X][2]) if nm == 'M21' else ('R2', 'R4' if full['R4'][-1] == '4' else 'R3')
                return dict(a=L2[I][2], b='L3', c='R0', d='R1', e='L4', f='L5', g=g, h=h)
            def sup(by, w=w):
                by = dict(by)
                if w:
                    v, = [v for v in by if by[v] == set(w)]; del by[v]
                else:
                    assert 'a' in by[1] and 'b' in by[2]; by[1] = (by.pop(2) | by[1]) - {'a', 'b'}
                return by.values()
            rows = check_rows(nm, B, fx, ports, sup, ups)
            pts = [ports({**fx, **u}) for u in ups]
            for r in rows:
                for u, s in enumerate(r):
                    assert s[S(pts[u]['g'])][-1] == 3 and s[S(pts[u]['h'])][-1] == (5 if X == 'Y' else 4)
            data[I, X, w] = (B, rows, pts)
    assert tot == len(bl)
    for M0 in MS:
        I = 'I' if M0[S('L2')] != S('L1') else 'II'; M = suppress(M0, S('L2'), S(L2[I][1])); u = 0; X = ''
        if nm == 'M21':
            X = 'X' if M[S('R2')] != S('R5') else 'Y'; M = suppress(M, S('R2'), S(R2[X][1]))
        else:
            u = 0 if M[S('R5')] != S('R3') else 1; M = suppress(M, S('R5'), S(('R3', 'R4')[u]))
        first, second = RULE[nm, I, X]; a = S(L2[I][2]); pt = data[I, X, first][2][u]
        w = first if M[a] != S(pt[first[1]]) else second
        B, rows, pts = data[I, X, w]
        if w: M = suppress(M, a, S(pts[u][w[1]]))
        else: M = identify(M, rows[0][u], a, S('L3'))
        assert closes(terminal_matching(finish(M, B, rows, pts[u], u, use)), M0), (nm, M0)
    return use

if __name__ == '__main__':
    for nm in NINE: print(nm, 'closed 10395/10395 by the written rule; block use', sorted(nine(nm).values()))
    for nm in ('M21', 'J1'): print(nm, 'closed 10395/10395 by the written rule; block use', sorted(eight(nm).values()))
    print('rows checked', nrows, '; systems checked', nsys)
    # printed rules of the eight-port cases, literal comparison with the text
    t = ' '.join(TEX.split())
    for (n, I, X), (p, q) in RULE.items():
        lead = 'In the case $\\mathrm{%s}%s$ we suppress $%s$ if $a$ and $%s$ are not paired' % (I, '\\,\\st ' + X if X else '', p, p[1])
        assert lead + (', and $%s$ otherwise.' % q if q else '. Otherwise we identify $1$ and $2$') in t, (n, I, X)
    print('rules of the text agree with the program')
