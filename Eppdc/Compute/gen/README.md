# Generators for the certificates in `Eppdc/Compute`

Not imported by Lean.  Nothing here is trusted: the kernel checks every certificate and the
completeness of the list of graphs (`classifyB`).

    clang++ -std=c++17 -O2 -o certs certs.cpp
    ./certs 5 400 1 > c5.txt        # 38 rooted types, under a minute
    ./certs 6 600 1 > c6.txt        # 312 rooted types, about half an hour in background mode
    python3 mk_lean.py c5.txt 5 38 ../Order5
    python3 mk_lean.py c6.txt 6 16 ../Order6
    python3 mk_lean.py marks c6.txt 16 ../Order6
    python3 mk_lean.py table        # number codes of the systems in Four.lean

* `certs.cpp` goes through the connected graphs on `0, ..., n-1` with eligible root `0`, one for each
  isomorphism type of rooted graphs, tries the orders that begin with the root, collects systems by
  a randomised search, and picks a small set of them that closes all perfect matchings greedily
  (the system that closes most of the remaining matchings first).  The output is one line
  `code k A_1 W_1 ... A_k W_k` for each type, in hexadecimal; `code` is the edge mask after
  relabelling the vertices by the flexible order.  The encodings are described in `Checker.lean`.
  The arguments are `n`, the number of systems collected before the greedy choice, and the seed.
* `mk_lean.py` writes the Lean files.  If the number of files for order six changes, the
  lists of parts in `../Order6.lean` and `../Order6/Codes.lean` have to be adapted.
* `mk_lean.py marks` writes `Order6/Marks.lean`; `Order6/Codes.lean` and `Order6.lean` are written by hand
  for 20 parts.
* Every part imports the previous one, so that `lake` never builds two of them at the same time.
* The delivered files for order six come from two runs: types 1 to 286 with seed 1 (before the limit
  of 300 rounds without a new matching was added to `certify`), types 287 to 312 with
  `SKIP=286 ./certs 6 600 2`.
* `mk_seven.py DIR` writes `DIR/Seven.lean` (the three graphs `seven231`, `seven321`, `seven222`); the
  program `certs` has to be in `DIR`.
