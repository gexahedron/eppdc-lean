# eppdc-lean

A Lean 4 formalisation of the main results of the paper [*Eulerian perfect path double covers*](https://hexagonmath.org/2612.11563v1) (Graph Puzzles VIII.1).

A *perfect path double cover* (PPDC) of a finite simple graph is an indexed family of paths.
Each edge lies on exactly two members and each vertex occurs exactly twice as an end,
counting both ends of a trivial path at its sole vertex. The cover is *Eulerian* if its
members can be listed cyclically and oriented so that consecutive members share an end and every
vertex occurs once as such a shared end.

## Results

All final statements are in `Eppdc/Claims.lean`; the definitions they use are in `Eppdc/Defs.lean`,
`Eppdc/CircleDefs.lean`, `Eppdc/SystemDefs.lean` and `Eppdc/Main/FromRoot.lean`.

| Lean name (`Eppdc.Claims.…`) | Statement | Paper |
|---|---|---|
| `eulerian_perfect_path_double_cover` | every connected finite graph has an Eulerian PPDC (the conjecture of Bondy) | Theorem 1.2 |
| `rooted_order` | a connected graph with at least five vertices has, for every eligible vertex `x`, a flexible order with smallest vertex `x` | Theorem 3.10 |
| `circle_cover` | for every circular order of the vertices there is a PPDC whose ends and transitions follow the order | Theorem 2.3 |
| `perfect_path_double_cover` | every finite graph has a PPDC (the theorem of Li) | consequence of Theorem 2.3 |
| `compatible_iff`, `compatible_of_isEdgeConnected_two` | a graph without isolated vertices has a compatible PPDC iff it has no vertex of degree one; in particular every 2-edge-connected graph with at least two vertices has one (the problem of Fouquet and Vanherpe) | Theorem 1.4 |

In `IsCompatible` the two ends at a vertex must have different neighbours on their members; a
trivial member has the same entry at both of its ends, so the definition excludes trivial members,
as the paper's definition does.

None of these theorems has a hypothesis beyond the paper's statement. The proof library contains no `sorry`, no new
axiom and no `native_decide`; `Audit/Axioms.lean` checks for every main theorem and for the key
intermediate ones that the axioms used are exactly `propext`, `Classical.choice` and `Quot.sound`.

## Building

Lean `v4.37.1` (see `lean-toolchain`) and the Mathlib revision fixed in `lakefile.toml`.

```sh
lake exe cache get
```

```sh
lake build
```

```sh
lake env lean Audit/Axioms.lean
```

The last command prints nothing when all checks pass. A full build of the project's own 250 modules
took about 80 minutes on a laptop with the settings of the lakefile; the kernel checks listed below
and the case tables of Appendix A dominate it.

## Layout

| Folder | Part of the paper |
|---|---|
| `Eppdc/Circle` | Section 2, covers from a circular order; compatible covers |
| `Eppdc/Systems`, `Eppdc/Main` | Section 3, arms, systems and flexible orders; the main theorem from the Rooted order theorem; complete graphs and graphs with at most four vertices |
| `Eppdc/Matchings`, `Eppdc/Joining` | Section 4, matchings of ports, exchanges, assignment rows, small trees, operations on the order |
| `Eppdc/Pair` | Section 6, adding an adjacent pair, appending a four-clique, relaxed arms |
| `Eppdc/Branch`, `Eppdc/Star` | Section 7, bridges, units at a cut vertex, the lemma on assignments at the centre, gluing |
| `Eppdc/BigBridge`, `Eppdc/Leaf` | Section 8, bridges with two non-trivial sides, a prescribed leaf |
| `Eppdc/TwoConn` | Section 9, the 2-connected case |
| `Eppdc/Cuts`, `Eppdc/Sweep`, `Eppdc/Relay` | Section 10, gluing beyond a cut vertex, two sweeps, relays, a disconnected branch |
| `Eppdc/Long` | Section 11, a connected branch with at least four vertices |
| `Eppdc/SmallCut` | Section 12, small branches, and the summary of the case of a cut vertex |
| `Eppdc/Large`, `Eppdc/Short`, `Eppdc/Double`, `Eppdc/DenseGlue` | Appendices A, B, C, the clique constructions |
| `Eppdc/Compute`, `Eppdc/Small` | a verified test of flexibility for small ordered graphs, and the statements proved with it |
| `Eppdc/Root.lean`, `Eppdc/Assembly.lean` | the induction and its assembly |
| `Eppdc/*Statements.lean`, `Eppdc/*Defs.lean` | the statements at the interfaces between the parts |
| `programs/` | the programs of the paper's section on checks by computer (independent of the Lean proof) |

## How the Lean proof is organised, and where it differs from the paper

The proofs follow the paper section by section, with the following exceptions.

1. **Orders five and six.** The Rooted order theorem for graphs with five and six vertices
   (Section 13 of the paper) is not formalised as written. Instead `Eppdc/Compute` contains a test of
   flexibility for ordered graphs on at most six vertices with a soundness proof, and the theorem is
   proved for every connected graph of order five or six with an eligible root by evaluating the test in the kernel on explicit
   lists of systems (`Eppdc.Compute.root_card_five`, `root_card_six`; between half an hour and an
   hour of kernel time). The lists were produced by the search program in `Eppdc/Compute/gen`; only
   their verification is part of the proof.
2. **The induction starts at seven.** Accordingly Sections 8 to 12 are formalised for graphs with at
   least seven vertices, and the branches of their proofs that occur only for five or six vertices
   are omitted: part (iv) of Lemma 8.7, Lemma 8.8, the cases with six vertices in Lemma 8.3 and
   Proposition 8.9, and the subsection of Section 12 on a disconnected graph and at most six
   vertices.
3. **Explicit small graphs.** Statements about one fixed small ordered graph are proved by the same
   kernel test in place of the paper's argument (`Eppdc/Small`):
   - Lemma 7.20 (three graphs of order four) and Lemma 7.4 (a triangle with a leaf);
   - the three graphs on five vertices that occur in the proof of Lemma 9.4 for seven vertices;
   - Lemmas 8.5 and 8.6 and the table in the proof of Proposition 12.7: here the families of systems
     printed in the paper are the ones that are checked;
   - the first assertion of Proposition 13.5 (two triangles joined by a bridge), Proposition 13.8 (a
     chain of three triangles) and Lemma 12.1 (three triangles with a common vertex): here the
     systems come from a search, and the paper's proofs of these three statements are not
     formalised;
   - in Lemma 11.1 the table for the ordinary exterior matchings is replaced by four such checks.
4. **Not formalised.** Section 5 (the separate proof for triangle-free graphs, which the main proof
   does not use), Section 14 (the complexity of the construction) and Section 15 (the description of
   the programs).
5. **Smaller differences inside proofs.** In the prescribed-leaf case a connected, not complete
   component with at least five vertices is placed as a single unit by the lemma on assignments at
   the centre, where the paper appends a pair. In the gluing lemmas the artificial leaf is a
   neighbour of the cut vertex on the other side. The lists of connected graphs on four vertices are
   obtained by a finite check. In Appendix A the alternatives inside some groups of the tables are
   reordered, and the central inventory identities are proved by induction on groups of four; in
   Appendix B inventories are handled as digits of numbers. The statements proved are those of the
   paper.

## Kernel computations

All computations are `decide` evaluated by the kernel. The files that take longest to compile, with
the times of one full build at background priority on a laptop (several files compile at once, so
the times of a file compiled alone are shorter):

| File | Content | Time |
|---|---|---|
| `Eppdc/Compute/Order6/Part*.lean` | all rooted graphs on six vertices | about 58 min in total |
| `Eppdc/Compute/Order5/Part1.lean` | all rooted graphs on five vertices | 3 min |
| `Eppdc/Large/Tables.lean` | the case tables of Appendix A | 12 min |
| `Eppdc/Large/LeafFlex.lean` | the boundary tables of Appendix A | 5 min |
| `Eppdc/Small/ThreeTriangles.lean` | three triangles with a common vertex (seven vertices) | 4 min |
| `Eppdc/Small/Chain.lean` | a chain of three triangles (seven vertices) | 4 min |

The files with long computations import each other in a chain, so that they are compiled one at a
time.

## Checking the statements

[Challenge.lean](Challenge.lean) imports only Mathlib. It states the six comparison
targets with intentional `sorry` placeholders. [Solution.lean](Solution.lean)
imports the proofs in [Eppdc/Claims.lean](Eppdc/Claims.lean) and proves each target.
The comparison files are separate from the default build. Run `lake build Challenge Solution`
to compile them. The warnings in Challenge are expected.

## Licence

Nikolay Ulyanov, 2026. Released under [Creative Commons Attribution 4.0 International](LICENSE).
Lean and Mathlib are separate dependencies with their own licences.
