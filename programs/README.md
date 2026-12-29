# Programs for "Eulerian perfect path double covers"

These are the programs described in the section "Checks by computer" of the paper. No proof of the paper
depends on them.

## Layout

- `parts/` : the sections of the paper as separate LaTeX files. Several programs read the tables of words from
  these files, so the tests apply to the printed tables.
- `checks/<section>/` : the tests for one section. `checks/eppdc_check.py` contains the common routines for arms,
  systems and exterior matchings; `checks/flex.cpp` is an exhaustive test of flexibility for small ordered graphs.
- `verification/` : the second verification of the rooted theorem for five to eight vertices
  (`verify_arms.cpp`, `replay13.cpp` and their input files).

| Folder | Section of the paper |
|---|---|
| `02_circle` | 2, covers from a circular order |
| `03_systems` | 3, arms, systems and flexible orders |
| `04_joining` | 4, choosing and joining local matchings |
| `05_triangle` | 5, triangle-free graphs |
| `06_pair` | 6, adding an adjacent pair |
| `07_branch` | 7, bridges and cut vertices |
| `08_induction` | 8 and 9, the induction and the 2-connected case |
| `09_cuts_a` | 10, a cut vertex with a disconnected branch |
| `09_cuts_b` | 11 and 12, the other cases with a cut vertex |
| `10_finite_a` to `10_finite_e` | 13, the graphs with five and six vertices |
| `A1_large`, `A2_short`, `A3_double` | Appendices A, B, C |

## Running

Python 3 (some programs need `networkx` and `numpy`) and a C++17 compiler. Start in `programs/` with Python assertions enabled. Compile the helpers first.

```sh
c++ -O3 -std=c++17 -o checks/04_joining/orders checks/04_joining/orders.cpp
c++ -O3 -std=c++17 -o checks/06_pair/flexpair checks/06_pair/flexpair.cpp
c++ -O3 -std=c++17 -o checks/07_branch/closeall checks/07_branch/closeall.cpp
c++ -O3 -std=c++17 -o checks/08_induction/armfam checks/08_induction/armfam.cpp
c++ -O3 -std=c++17 -o checks/08_induction/listflex checks/08_induction/listflex.cpp
c++ -O3 -std=c++17 -o checks/09_cuts_a/fam checks/09_cuts_a/fam.cpp
c++ -O3 -std=c++17 -o checks/09_cuts_b/flexd checks/09_cuts_b/flexd.cpp
c++ -O3 -std=c++17 -o checks/10_finite_c/flex checks/10_finite_c/flex.cpp
c++ -O3 -std=c++17 -o checks/A2_short/famflex checks/A2_short/famflex.cpp
c++ -O3 -std=c++17 -o checks/flex checks/flex.cpp
```

In Appendix C the clique has order m − 1. The `--all7` option enumerates all exterior matchings through m = 7. The last command covers m = 8, including all six possible degrees of the extra vertex in this construction.

```sh
(cd checks/A1_large && python3 check_families.py)
(cd checks/A3_double && python3 check_all.py 40 100 --all7)
python3 checks/A3_double/check_m8.py
```

To reproduce the second verification, run the following commands from `programs/`.

```sh
cd verification
c++ -O3 -std=c++17 verify_arms.cpp -o verify
./verify 5 roots5_13.txt
./verify 6 roots6_13.txt
./verify 7 --reductions roots7_13.txt
./verify 8 --reductions roots8_13.txt
c++ -O3 -std=c++17 replay13.cpp -o replay
./replay
```
