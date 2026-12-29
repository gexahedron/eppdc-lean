"""Checks of the constructions: every contact pattern, every scheme, and the choice of the proof for every M."""
import itertools, random, re, os
from schemes import *
from eppdc_check import *
random.seed(1)

def new_edges(n, contacts, y, x):
    E = []
    for c, t in contacts.items():
        if t in 'ac': E.append((c, y))
        if t in 'bc': E.append((c, x))
    return E

def choose(B_list, M, need_open=True):
    for W, B in B_list:
        if any(M[p] not in B for p in B) and all(M[p] != B[p] for p in B): return W
    return None

def main():
    # 1. schemes for all contact patterns with at most 7 contacts
    ns = np = 0
    for m in range(1, 8):
        for pat in itertools.product('abc', repeat=m):
            con = dict(enumerate(pat))
            if not (hyp_i(con) or hyp_ii(con)): continue
            np += 1
            for kind, L in pair_schemes(m, con).items():
                for W in L:
                    ns += 1
                    e = scheme_errors(m, [m, m+1], new_edges(m, con, m, m+1) + [(m, m+1)], con, W)
                    assert not e, (pat, kind, e)
    print('pair: contact patterns', np, 'schemes valid', ns)
    # 2. for every exterior matching the prescribed scheme exists (the order open / closed / obstruction)
    cnt = 0
    def solve(n, con, M):
        sch = {k: [(W, rest(n, W)) for W in L] for k, L in pair_schemes(n, con).items()}
        S = set(sch['open'][0][1])
        if any(M[p] not in S for p in S): return choose(sch['open'], M)
        return choose(sch['closed'], M) or choose(sch['obstr'], M)
    for m in range(1, 5):
        st = starts(m + 2)
        Ms = list(all_matchings(st)) if m <= 3 else None
        for pat in itertools.product('abc', repeat=m):
            con = dict(enumerate(pat))
            if not (hyp_i(con) or hyp_ii(con)): continue
            for M in (Ms if Ms else all_matchings(st)):
                assert solve(m, con, M) is not None, (pat, M); cnt += 1
    print('pair: (pattern, matching) with a prescribed scheme', cnt)
    for m in (5, 6, 7):
        st = starts(m + 2)
        for pat in itertools.product('abc', repeat=m):
            con = dict(enumerate(pat))
            if not (hyp_i(con) or hyp_ii(con)): continue
            S = sorted(rest(m, pair_schemes(m, con)['open'][0]))
            for t in range(12):
                q = st[:]; random.shuffle(q)
                if t % 2:                     # force the closed case
                    T = S[:]; random.shuffle(T); q = T + [s for s in q if s not in S]
                M = {}
                for u, v in zip(q[::2], q[1::2]): M[u] = v; M[v] = u
                assert solve(m, con, M) is not None; cnt += 1
    print('  with samples for 5-7 contacts', cnt)
    # 3. table of the four-clique
    from itertools import combinations
    K = list(combinations(range(4), 2)); org = [(0,1),(1,-1),(1,1),(2,-1),(2,1),(3,1)]
    mats = []
    for line in TABLE.splitlines():
        f = line.split(); w = [tuple(map(int, t)) for t in f[4:]]
        for s, u in zip(org, w): assert is_arm(K, s, u), (line, s, u)
        assert w[6][0] == w[7][0] == 3 and is_path(K, w[6]) and is_path(K, w[7]) and 0 not in w[6]
        use = {}
        for u in w:
            for e in zip(u, u[1:]): use[frozenset(e)] = use.get(frozenset(e), 0) + 1
        assert all(use[frozenset(e)] == (1 if e == (0, 3) else 2) for e in K)
        A = {}
        for v in range(4):
            p, q = [i for i in range(8) if w[i][-1] == v]; A[p] = q; A[q] = p
        assert A == {int(x): int(y) for pr in f[:4] for x, y in (pr, pr[::-1])}, line
        mats.append(A)
    assert family_flexible(mats, list(range(8)))[0]
    print('kfour table: 8 rows valid; 8 matchings flexible on 105 exterior matchings')
    tex = os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../parts/06_pair.tex')
    if os.path.exists(tex):
        T = open(tex).read()
        rows = re.findall(r'^\\txt\{(\d\d)\}((?:\s*&\s*\\txt\{\d+\}){11})\s*\\\\', T, re.M)
        got = [' '.join([a] + re.findall(r'\{(\d+)\}', b)) for a, b in rows]
        assert got == TABLE.splitlines(), got
        print('table in the tex file agrees with the checked data')
    # 4. kfour schemes for all patterns
    ns = 0
    for m in range(2, 7):
        for pat in itertools.product('abc', repeat=m):
            if pat[-1] != 'b' or 'a' not in pat: continue
            con = dict(enumerate(pat)); A, B = kfour_schemes(m, con)
            E = new_edges(m, con, m, m+3) + [(m+i, m+j) for i, j in K]
            for W in A + B:
                e = scheme_errors(m, range(m, m+4), E, con, W); assert not e, (pat, e, W); ns += 1
            sa, sb = set(rest(m, A[0])), set(rest(m, B[0]))
            assert all(set(rest(m, W)) == sa for W in A) and all(set(rest(m, W)) == sb for W in B)
            assert len(sa) == 8 and len(sa - sb) == 1
    print('kfour: schemes valid', ns)
    # 5. full systems: D flexible with <= 3 vertices, every contact set, every M; D with 4 vertices sampled
    tot = 0
    for n in (1, 2, 3, 4):
        pairs = list(combinations(range(n), 2))
        for code in range(1 << len(pairs)):
            ED = [p for t, p in enumerate(pairs) if code >> t & 1]
            if not order_flexible(n, ED)[0]: continue
            systems = list(all_systems(n, ED))
            for pat in itertools.product('-abc', repeat=n):
                con = {i: t for i, t in enumerate(pat) if t != '-'}
                for kind in ('pair', 'kfour'):
                    if kind == 'pair':
                        if not con or not (hyp_i(con) or hyp_ii(con)): continue
                        N = n + 2; E = ED + new_edges(n, con, n, n+1) + [(n, n+1)]
                    else:
                        if not con or con[max(con)] != 'b' or 'a' not in con.values(): continue
                        N = n + 4; E = ED + new_edges(n, con, n, n+3) + [(n+i, n+j) for i, j in K]
                        A, B = kfour_schemes(n, con); A = [(W, rest(n, W)) for W in A]; B = [(W, rest(n, W)) for W in B]
                    st = starts(N)
                    if N <= 5: Ms = all_matchings(st)
                    else:
                        Ms = []
                        for t in range(25):
                            q = st[:]; random.shuffle(q)
                            if t % 3 == 0:
                                S = list(rest(n, pair_schemes(n, con)['open'][0])) if kind == 'pair' else list(A[0][1])
                                random.shuffle(S); q = S + [s for s in q if s not in S]
                            M = {}
                            for u, v in zip(q[::2], q[1::2]): M[u] = v; M[v] = u
                            Ms.append(M)
                    for M in Ms:
                        if kind == 'pair': cand = [solve(n, con, M)]
                        else:
                            S = A[0][1]
                            cand = [W for W, _ in (A if any(M[p] not in S for p in S) else B)]
                        ok = False
                        for W in cand:
                            for sD in systems:
                                G = combine(n, W, sD)
                                if closes(terminal_matching(G), M):
                                    assert not system_errors(N, E, G); ok = True; break
                            if ok: break
                        assert ok, (kind, ED, con, M); tot += 1
    print('combined systems: exterior matchings closed as in the proofs', tot)

if __name__ == "__main__":
    main()
