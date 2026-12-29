import os, re, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..'))
from eppdc_check import *
TEX = open(os.path.join(HERE, '..', '..', 'parts', '10_finite_b.tex')).read()

def data(name):
    """rows (lists of raw cells) of the table that follows the comment '% DATA name' in the part file"""
    t = TEX.split('% DATA ' + name + '\n', 1)[1]
    t = t.split('\\midrule', 1)[1].split('\\bottomrule', 1)[0]
    t = re.sub(r'\\midrule|\\addlinespace\[2pt\]', '', t)
    return [[c.strip() for c in r.split('&')] for r in t.split('\\\\') if r.strip()]
def tx(cell): return re.findall(r'\\txt\{(\d+)\}', cell)
def W(s): return tuple(int(c) for c in s)
def S(name): return (int(name[1]), -1 if name[0] == 'L' else 1)          # 'L3' -> 3^-, 'R0' -> 0^+
def sysm(d): return {S(k): W(v) for k, v in d.items()}
def edges(txt): return [(int(e[0]), int(e[1])) for e in txt.split(',')]
def count(words):
    c = {}
    for w in words:
        for a, b in zip(w, w[1:]): k = ''.join(sorted(a + b)); c[k] = c.get(k, 0) + 1
    return c
def esum(txt):
    """'2(01+12)+34' -> multiplicities"""
    c = {}
    for part in re.findall(r'\d\([^)]*\)|\d\d', txt):
        m, es = (int(part[0]), part[2:-1].split('+')) if '(' in part else (1, [part])
        for x in es: k = ''.join(sorted(x)); c[k] = c.get(k, 0) + m
    return c
ST6 = starts(6); IDX = {s: i for i, s in enumerate(ST6)}
def vec(A): return tuple(IDX[A[s]] for s in ST6)
def cl(a, m):
    p = 0; n = 0
    while True:
        p = m[a[p]]; n += 2
        if p == 0: return n == len(a)
MS = [vec(M) for M in all_matchings(ST6)]
def good(n, E, d, sums=None):
    s = sysm(d) if isinstance(next(iter(d)), str) else d
    err = system_errors(n, E, s); assert not err, (d, err)
    return vec(terminal_matching(s))
def flexible(vs, Ms=None):
    vs = list(set(vs)); return all(any(cl(a, m) for a in vs) for m in (Ms or MS))
