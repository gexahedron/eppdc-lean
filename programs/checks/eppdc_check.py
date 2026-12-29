"""Helpers for checking arms, systems and flexibility (Graph Puzzles VIII.1).

Conventions
-----------
* An ordered graph is given by ``n`` and a collection of edges on the vertices 0..n-1 in their natural
  order.  For another order, relabel the vertices by their ranks first (``relabel``).
* A start is a pair ``(v, sign)`` with ``sign`` in ``(-1, +1)``: ``(v, -1)`` is v^- and ``(v, +1)`` is v^+.
* An arm is a tuple of vertices ``(v, v1, ..., vk)``; the trivial arm is ``(v,)``.
* A system is a dict ``{start: arm}`` with one arm for each of the 2n starts.
* A perfect matching of a set of ports is a dict ``mate`` with ``mate[p] == q`` and ``mate[q] == p``.

Nothing here reads the source manuscript; the functions implement the definitions of
``build/parts/framework_core.tex`` directly.
"""
from itertools import combinations


def norm_edges(edges):
    return {frozenset(e) for e in edges}


def relabel(order, edges):
    """Return the edges after renaming each vertex by its rank in ``order`` (a list of all vertices)."""
    rank = {v: i for i, v in enumerate(order)}
    return {frozenset((rank[a], rank[b])) for a, b in (tuple(e) for e in edges)}


def starts(n):
    return [(v, s) for v in range(n) for s in (-1, +1)]


def is_path(edges, word):
    E = norm_edges(edges)
    return len(set(word)) == len(word) and all(frozenset((a, b)) in E for a, b in zip(word, word[1:]))


def is_arm(edges, start, word, relaxed=None):
    """``word`` is an arm at ``start``: a path from the origin with all later vertices on the side of the sign.

    ``relaxed`` may be a function ``(start, word) -> bool`` that replaces the sign condition (used for
    constructions in which a local sign is relaxed)."""
    v, s = start
    if not word or word[0] != v or not is_path(edges, word):
        return False
    if relaxed is not None:
        return relaxed(start, word)
    return all((w > v) if s > 0 else (w < v) for w in word[1:])


def edge_uses(system):
    uses = {}
    for word in system.values():
        for a, b in zip(word, word[1:]):
            e = frozenset((a, b))
            uses[e] = uses.get(e, 0) + 1
    return uses


def system_errors(n, edges, system, relaxed=None):
    """Return a list of human-readable violations of Definition (system); empty list = valid system."""
    E = norm_edges(edges)
    errs = []
    if set(system) != set(starts(n)):
        errs.append("starts missing or unknown: %s" % sorted(set(system) ^ set(starts(n))))
    for st, word in system.items():
        if not is_arm(E, st, tuple(word), relaxed):
            errs.append("not an arm at %s: %s" % (st, word))
    uses = edge_uses(system)
    for e in E:
        if uses.get(e, 0) != 2:
            errs.append("edge %s used %d times" % (sorted(e), uses.get(e, 0)))
    for e in uses:
        if e not in E:
            errs.append("non-edge %s used" % sorted(e))
    for v in range(n):
        k = sum(1 for w in system.values() if w[-1] == v)
        if k != 2:
            errs.append("vertex %d is the terminal vertex of %d arms" % (v, k))
    return errs


def terminal_matching(system):
    """The perfect matching A(Sigma) on the starts, as a dict start -> start."""
    by_end = {}
    for st, word in system.items():
        by_end.setdefault(word[-1], []).append(st)
    mate = {}
    for v, pair in by_end.items():
        assert len(pair) == 2, (v, pair)
        a, b = pair
        mate[a], mate[b] = b, a
    return mate


def components(A, M):
    """Number of components (cycles) of Gamma(A, M)."""
    seen, c = set(), 0
    for p in A:
        if p in seen:
            continue
        c += 1
        q = p
        while q not in seen:
            seen.add(q)
            q = A[q]
            seen.add(q)
            q = M[q]
    return c


def closes(A, M):
    return components(A, M) == 1


def all_matchings(ports):
    """All perfect matchings of the list ``ports`` as dicts."""
    ports = list(ports)
    if not ports:
        yield {}
        return
    p = ports[0]
    for i in range(1, len(ports)):
        q = ports[i]
        rest = ports[1:i] + ports[i + 1:]
        for m in all_matchings(rest):
            m = dict(m)
            m[p], m[q] = q, p
            yield m


def _key(A):
    return frozenset(frozenset((p, q)) for p, q in A.items())


def family_flexible(matchings, ports=None):
    """Exact test: is the list of perfect matchings (dicts) flexible?  Returns (True, None) or
    (False, M) with an exterior matching M that no member closes.  Exponential in the number of ports;
    fine up to 12 ports."""
    uniq = {}
    for A in matchings:
        uniq[_key(A)] = A
    fam = list(uniq.values())
    if not fam:
        return False, None
    if ports is None:
        ports = sorted(fam[0])
    for M in all_matchings(ports):
        if not any(closes(A, M) for A in fam):
            return False, M
    return True, None


def all_arms(n, edges, start, relaxed=None):
    E = norm_edges(edges)
    adj = {v: [w for w in range(n) if frozenset((v, w)) in E] for v in range(n)}
    v, s = start
    out = []

    def rec(word):
        if relaxed is None or relaxed(start, tuple(word)):
            out.append(tuple(word))
        for w in adj[word[-1]]:
            if w in word:
                continue
            if relaxed is None and not ((w > v) if s > 0 else (w < v)):
                continue
            word.append(w)
            rec(word)
            word.pop()

    rec([v])
    return out


def all_systems(n, edges, relaxed=None, require=None):
    """Generate all systems of the ordered graph (slow beyond 6 vertices).  ``require`` may be a function
    ``system -> bool`` used as a final filter."""
    E = norm_edges(edges)
    sts = starts(n)
    arms = [all_arms(n, E, st, relaxed) for st in sts]
    cnt = {e: 0 for e in E}
    ends = [0] * n
    cur = {}

    def rec(i):
        if i == len(sts):
            if all(c == 2 for c in cnt.values()) and all(k == 2 for k in ends):
                sysm = dict(cur)
                if require is None or require(sysm):
                    yield sysm
            return
        for word in arms[i]:
            if ends[word[-1]] == 2:
                continue
            es = [frozenset((a, b)) for a, b in zip(word, word[1:])]
            if any(cnt[e] == 2 for e in es):
                continue
            for e in es:
                cnt[e] += 1
            ends[word[-1]] += 1
            cur[sts[i]] = word
            yield from rec(i + 1)
            ends[word[-1]] -= 1
            for e in es:
                cnt[e] -= 1
        cur.pop(sts[i], None)

    yield from rec(0)


def order_flexible(n, edges, relaxed=None, require=None):
    """Is the natural order 0..n-1 of the graph flexible (optionally within the systems passing
    ``require``)?  Returns (bool, unanswered exterior matching or None)."""
    mats = {}
    for sysm in all_systems(n, edges, relaxed, require):
        A = terminal_matching(sysm)
        mats[_key(A)] = A
    return family_flexible(list(mats.values()), starts(n))


def parse_word(text, alphabet=None):
    """Turn a word such as '503142' (or 'B1A2583746' with A=10, B=11) into a tuple of vertices."""
    out = []
    for ch in text.strip():
        if alphabet and ch in alphabet:
            out.append(alphabet[ch])
        elif ch.isdigit():
            out.append(int(ch))
        elif ch.isalpha():
            out.append(10 + ord(ch.upper()) - ord('A'))
        else:
            raise ValueError("bad letter %r in %r" % (ch, text))
    return tuple(out)


if __name__ == "__main__":
    # Self-test on facts that are easy to verify independently.
    path3 = [(0, 1), (1, 2)]
    ok, bad = order_flexible(3, path3)
    assert ok, bad
    c4 = [(0, 1), (1, 2), (2, 3), (0, 3)]
    ok, bad = order_flexible(4, c4)
    assert not ok                                   # the 4-cycle in cyclic order is not flexible
    k4 = list(combinations(range(4), 2))
    ok, bad = order_flexible(4, k4)
    assert not ok                                   # cliques are never flexible
    n_sys = sum(1 for _ in all_systems(4, [(0, 1), (1, 2), (2, 3)]))
    assert n_sys == 16, n_sys
    print("eppdc_check self-test passed")
