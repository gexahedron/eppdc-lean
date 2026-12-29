"""Appendix C, m = 8. Test K7 with the extra vertex against every exterior matching.

From checks/ compile the existing helper once and run
    c++ -std=c++17 -O3 -o A2_short/famflex A2_short/famflex.cpp
    python3 A3_double/check_m8.py
The matching test is independent of the choice of search order in check_all.py.
For each degree we construct a fixed family of valid units from the paper's tables.
We send the distinct terminal matchings to famflex for exhaustive testing.
"""
from itertools import product
from pathlib import Path
import random
import subprocess

from model import (F1, F2, cuts, kind, leaf_short, match, near, op_cut, op_leaf,
                   op_two, unit_errors)
from eppdc_check import system_errors

FAMFLEX = Path(__file__).resolve().parents[1] / "A2_short" / "famflex"


def systems(blocks, edges, count):
    """Enumerate and validate all products on the underlying ordered graph."""
    for group in product(*blocks):
        S = {p: w for option in group for p, w in option.items()}
        assert len(S) == sum(map(len, group))
        assert not system_errors(count, edges, S)
        yield S


def extend(d):
    """Return v, the ordered clique, the neighbours of v, and a unit system."""
    if kind(8, d) == "two":
        n = 6
        blocks, edges = near(n)
        steps = cuts(n)[:d - 2]
        C = {0, n} | {z for _, z in steps}
        for S in systems(blocks, edges, n + 1):
            for U in op_two(S, 0, n, -1):
                a = (n, -1)
                for j, z in steps:
                    U = op_cut(U, a, (j, -1), z, -1)
                    a = (j, -1)
                yield -1, list(range(n + 1)), C, U
    else:
        assert kind(8, d) == "leaf"
        blocks, edges, lost = leaf_short(8, 7 - d)
        C = set(range(2, 9)) - lost
        for S in systems(blocks, edges, 9):
            U = op_leaf(S, 0, 1)
            if U is not None:
                yield 1, list(range(2, 9)), C, U


def check_degree(d):
    mats = set()
    count = 0
    graph = None
    for v, V, C, U in extend(d):
        E = {(a, b) for b in V for a in V if a < b} | {(v, x) for x in C}
        if graph is None:
            graph = (v, V, E)
        assert graph == (v, V, E) and len(C) == d and max(V) in C
        assert C <= set(V) and not unit_errors(v, V, E, U)
        if d == 7:
            assert max(V) in U[F1]
        ports = [(t, s) for t in V for s in (-1, 1)] + [F1, F2]
        assert len(ports) == 16
        ix = {p: i for i, p in enumerate(ports)}
        A = match(U)
        mates = tuple(ix[A[p]] for p in ports)
        assert all(i != a and mates[a] == i for i, a in enumerate(mates))
        mats.add(mates)
        count += 1
    assert mats
    rows = sorted(mats)
    random.Random(12).shuffle(rows)  # Changes the search order only, no sampling.
    data = "16 %d\n" % len(rows) + "\n".join(" ".join(map(str, a)) for a in rows) + "\n"
    out = subprocess.run([str(FAMFLEX), "all"], text=True, input=data,
                         capture_output=True, check=True)
    print("m=8, d=%d, %d unit systems, %d terminal matchings, tested and unclosed:"
          % (d, count, len(rows)), out.stdout.strip(), flush=True)
    assert out.stdout.split() == ["2027025", "0"], out


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so that the mathematical checks are enabled.")
    for d in range(2, 8):
        check_degree(d)
