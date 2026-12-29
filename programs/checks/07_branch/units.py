"""Units at a cut vertex: enumeration straight from the definitions of build/parts/07_branch.tex.

v = 0, a unit on the right has D = {1..d}.  Starts of D are (x, -1), (x, +1); departures ('F', i);
arrival ports ('E', i).  A unit on the left is the reflection x -> -x.
"""
import os, subprocess, sys
from itertools import combinations, permutations, product
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import eppdc_check as ec
HERE = os.path.dirname(os.path.abspath(__file__))


def flexible_many(instances):
    """instances: list of (ports, list of matchings as dicts).  Exact test by closeall."""
    out = [str(len(instances))]
    for ports, mats in instances:
        ix = {p: i for i, p in enumerate(ports)}
        rows = {tuple(ix[A[p]] for p in ports) for A in mats}
        out.append("%d %d" % (len(ports), len(rows)))
        out += [" ".join(map(str, r)) for r in rows]
    res = subprocess.run([os.path.join(HERE, 'closeall')], input="\n".join(out), text=True,
                         capture_output=True, check=True).stdout.split("\n")
    return [r.startswith('1') for r in res[:len(instances)]]


def paths_from(adj, x, ok):
    out = []
    def rec(w):
        out.append(tuple(w))
        for y in adj[w[-1]]:
            if y not in w and ok(y):
                w.append(y); rec(w); w.pop()
    rec([x])
    return out


def path_systems(edges, options, demand):
    """All choices of one path per port with every edge on two paths and demand[x] paths ending at x."""
    ports = list(options); cnt = {e: 0 for e in edges}; ends = dict.fromkeys(demand, 0); cur = {}
    res = []
    opts = {p: [(w, [frozenset(t) for t in zip(w, w[1:])]) for w in options[p]] for p in ports}
    last = {}
    for i, p in enumerate(ports):
        for w, es in opts[p]:
            for e in es: last.setdefault(e, {}).setdefault(i, 1)
    later = {e: [sum(1 for j in last.get(e, {}) if j > i) for i in range(len(ports))] for e in edges}
    def rec(i):
        if i == len(ports):
            res.append(dict(cur)); return
        for w, es in opts[ports[i]]:
            if ends[w[-1]] == demand[w[-1]] or any(cnt[e] == 2 for e in es): continue
            for e in es: cnt[e] += 1
            ends[w[-1]] += 1; cur[ports[i]] = w
            if all(cnt[e] + later[e][i] >= 2 for e in edges): rec(i + 1)
            ends[w[-1]] -= 1
            for e in es: cnt[e] -= 1
    rec(0)
    return res


def unit_systems(d, edges, k):
    """All k-fold unit systems on v = 0, D = 1..d; ``edges`` contains the spokes 0x."""
    E = {frozenset(e) for e in edges}
    adj = {x: [y for y in range(d + 1) if frozenset((x, y)) in E] for x in range(d + 1)}
    opt = {}
    for i in range(k): opt['F', i] = [w for w in paths_from(adj, 0, lambda y: y > 0) if len(w) > 1]
    for x in range(1, d + 1):
        opt[x, -1] = paths_from(adj, x, lambda y: y < x)
        opt[x, 1] = paths_from(adj, x, lambda y: y > x)
    return path_systems(E, opt, {**{x: 2 for x in range(1, d + 1)}, 0: k})


def pairs_to_matching(pairs):
    A = {}
    for p, q in pairs: A[p] = q; A[q] = p
    return A


def by_end(U):
    t = {}
    for p, w in U.items(): t.setdefault(w[-1], []).append(p)
    return t


def fixed_matching(U):
    return pairs_to_matching([q for x, q in by_end(U).items() if x != 0])


def linked_matchings(U, k):
    t = by_end(U); base = [q for x, q in t.items() if x != 0]
    return [pairs_to_matching(base + [(a, ('E', i)) for i, a in enumerate(perm)]) for perm in permutations(t[0])]


def strong_matching(U):
    return pairs_to_matching(list(by_end(U).values()))


def arrivals(U):
    return tuple(sorted(p for p, w in U.items() if w[-1] == 0))


def units_on(d, edges):
    """All maximal units on v+D: list of (k, kind, systems)."""
    res, inst = [], []
    for k in (1, 2):
        S = unit_systems(d, edges, k)
        if not S: continue
        cls = {}
        for U in S: cls.setdefault(arrivals(U), []).append(U)
        for a, us in cls.items():
            m = [fixed_matching(U) for U in us]
            res.append((k, 'fixed', us)); inst.append((sorted(m[0], key=str), m))
        m = [A for U in S for A in linked_matchings(U, k)]
        res.append((k, 'linked', S)); inst.append((sorted(m[0], key=str), m))
    ok = flexible_many(inst)
    return [r for r, f in zip(res, ok) if f]


def ordered_D(d):
    """All ordered graphs on v = 0, D = 1..d with at least one spoke (D need not be connected)."""
    allE = list(combinations(range(1, d + 1), 2))
    for m in range(2 ** len(allE)):
        inner = [e for i, e in enumerate(allE) if m >> i & 1]
        for s in range(1, 2 ** d):
            yield inner + [(0, x) for x in range(1, d + 1) if s >> (x - 1) & 1]


def closes_random(mats, ports, trials, rnd):
    for _ in range(trials):
        q = ports[:]; rnd.shuffle(q)
        M = pairs_to_matching(zip(q[::2], q[1::2]))
        if not any(ec.closes(A, M) for A in mats): return M
    return None
