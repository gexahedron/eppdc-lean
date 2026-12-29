#!/usr/bin/env python3
"""Lean source of the certificate files in Eppdc/Small (not trusted; the kernel checks everything).

usage: mk_small.py double                     > ../Double.lean
       mk_small.py barbell  FILE              > ../Barbell.lean    FILE: output of certs 6 600 1 30f1
       mk_small.py words NAME FILE            > ../NAME.lean       FILE: output of words.cpp
"""
import sys
from itertools import product

def enc(words):
    """(terminal matching, system) in the encoding of Checker.lean; words of 0-, 0+, 1-, 1+, ..."""
    t = [w[-1] for w in words]
    A = W = 0
    for i in range(len(words)):
        j, = [j for j in range(len(words)) if j != i and t[j] == t[i]]
        A |= (8 * j) << (8 * i)
    for w in reversed(words):
        W = W << 3 | 7
        for c in reversed(w):
            W = W << 3 | (int(c) + 1)
    return f"(0x{A:x}, 0x{W:x})"

def diamond():
    for (f1, f2), (l1, l2, l3), (r1, r2) in product(
            [("0132", "021"), ("021", "0132")], [("10", "20", "31"), ("1", "20", "310")],
            [("123", "2"), ("12", "23")]):
        yield [f2, f1, l1, r1, l2, r2, l3, "3"]

TAB = {  # F1, F2, L5, R2 in the two columns of the table, vertices 1, ..., 5 as in the paper
    "square": [("152", "1543", "52314", "23"), ("152", "15234", "5413", "23")],
    "diamond": [("1532", "1543", "52314", "253"), ("1532", "15234", "5413", "253")],
    "paw": [("1532", "1543", "5314", "23"), ("1532", "1534", "5413", "23")]}

def full(d):
    for (l3, l4), (r3, r4), (f1, f2, l5, r2), sw in product(
            [("31", "412"), ("312", "41")], [("345", "4"), ("34", "45")], TAB[d], [0, 1]):
        if sw: f1, f2 = f2, f1
        yield ["".join(str(int(c) - 1) for c in w) for w in [f2, f1, "21", r2, l3, r3, l4, r4, l5, "5"]]

def clist(rows): return ",\n".join("  " + r for r in rows) + "]\n"

HEAD = "module\n\npublic import %s\n%s\n/-!\n%s-/\n\n@[expose] public section\n\nnamespace Eppdc.Small\n\nopen Eppdc SimpleGraph%s\n\n"
MASK = '''theorem isMask_%s : IsMask %s 0x%x := by
  unfold IsMask %s
  simp only [fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
  decide

'''
def proof_for_words(thm, mask):
    """Split the seven-vertex check at the first partner of port 0."""
    certs = thm + "Certs"
    ports = list(range(8, 8 * 14, 8))
    step = f"flexStep (flexB 3) 0 ({certs}.map Prod.fst)"
    o = f'''
-- Check the systems and the thirteen possible partners of port 0 separately.
-- Each kernel reduction then retains the intermediate terms for only one branch.
private theorem {certs}_systems :
    {certs}.all (sysWordsB 7 0x{mask:x}) = true := by decide +kernel

'''
    for i, v in enumerate(ports):
        # allSplits stores the partners already visited in reverse order.
        o += f'''private theorem {certs}_port{v} :
    {step} {v}
      (List.append {ports[:i][::-1]} {ports[i+1:]}) = true := by decide +kernel

'''
    o += f'''private theorem {certs}_cons {{f : ℕ → List ℕ → Bool}} {{pre post : List ℕ}} {{v : ℕ}}
    (head : f v (List.append pre post) = true) (tail : allSplits f (v :: pre) post = true) :
    allSplits f pre (v :: post) = true := by
  rw [allSplits_cons, cond_false_eq_true]
  exact ⟨head, tail⟩

theorem {certs}_ok : checkWords 4 0x{mask:x} {certs} = true := by
  unfold checkWords
  refine cond_false_eq_true.mpr ⟨{certs}_systems, ?_⟩
  change allSplits ({step}) []
    {ports} = true
'''
    for v in ports:
        o += f"  refine {certs}_cons {certs}_port{v} ?_\n"
    return o + "  exact allSplits_nil _ _\n"

if sys.argv[1] == "double":
    o = HEAD % ("Eppdc.Small.Wrap", "", '''# Two small strong double systems

Lemmas `ind:diamond` and `ind:fourfull` with the families of the paper: eight on the diamond and
sixteen on each of the three graphs with five vertices.  The kernel checks that every family is a
two-fold unit system and that every perfect matching of the starts is closed by one of them.
''', " Compute")
    o += '''/-- A list of certificates that passes the check for relaxed systems with the free start `0⁻` and
whose words at `0⁻` and `0⁺` are nontrivial gives a strong double system. -/
theorem strongDouble_of_check {k c : ℕ} (hk : k ≤ 13) {G : SimpleGraph (Fin (k + 3))}
    (hG : IsMask G c) {L : List (ℕ × ℕ)} (h : checkRelaxed k c [0] L = true)
    (h1 : ∀ x ∈ L, 2 ≤ (sysOf (k + 3) x.2 (0, true)).length)
    (h2 : ∀ x ∈ L, 2 ≤ (sysOf (k + 3) x.2 (0, false)).length) :
    StrongDouble (natOrder G) 0 (finSysSet (k + 3) L) := by
  have e : {s : Start (Fin (k + 3)) | startNum (s.1.1, s.2) ∈ [0]} = {(0, false)} := by
    ext ⟨v, b⟩
    simp only [Set.mem_ofPred_eq, List.mem_singleton, Set.mem_singleton_iff, Prod.mk.injEq,
      startNum, Fin.ext_iff, Fin.val_zero]
    cases b <;> simp
  refine ⟨Finset.mem_univ _, fun u _ => ?_, e ▸ checkRelaxed_fin hk hG h, ?_⟩
  · change ((0 : Fin (k + 3)).1 : ℤ) ≤ (u.1 : ℤ)
    simp
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [finSys, List.length_map]; exact h1 x hx
    · rw [finSys, List.length_map]; exact h2 x hx

'''
    for name, mask, txt, k, rows in [
            ("diamondFour", 0x37, "The eight families in the proof of `ind:diamond`.", 1, diamond()),
            ("squareFull", 0x2ef, "The sixteen families in the proof of `ind:fourfull` for the square.", 2, full("square")),
            ("diamondFull", 0x3ef, "The sixteen families in the proof of `ind:fourfull` for the diamond.", 2, full("diamond")),
            ("pawFull", 0x36f, "The sixteen families in the proof of `ind:fourfull` for the paw.", 2, full("paw"))]:
        o += MASK % (name, name, mask, name)
        o += f"/-- {txt} -/\ndef {name}Certs : List (ℕ × ℕ) := [\n" + clist(map(enc, rows)) + "\n"
        o += f'''theorem strongDouble_{name} : StrongDouble (natOrder {name}) 0 (finSysSet {k+3} {name}Certs) :=
  strongDouble_of_check (k := {k}) (by norm_num) isMask_{name} (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

'''
    o += '''/-- **Lemma `ind:diamond`**: the diamond has a strong double system at `0` in which the arm at `3⁻`
is nontrivial in every member. -/
theorem diamondDouble : DiamondDoubleStatement := by
  refine ⟨_, strongDouble_diamondFour, ?_⟩
  have h : ∀ x ∈ diamondFourCerts, 2 ≤ (sysOf 4 x.2 (3, false)).length := by decide +kernel
  rintro _ ⟨x, hx, rfl⟩
  rw [finSys, List.length_map]
  exact h x hx

/-- **Lemma `ind:fourfull`**: a square, a diamond or a paw together with a vertex adjacent to all of
it has a strong double system at this vertex. -/
theorem fourFull : FourFullStatement :=
  ⟨⟨_, strongDouble_squareFull⟩, ⟨_, strongDouble_diamondFull⟩, ⟨_, strongDouble_pawFull⟩⟩

end Eppdc.Small
'''
elif sys.argv[1] == "barbell":
    r = open(sys.argv[2]).read().split()
    assert r[0] == "30f1" and len(r) == 2 + 2 * int(r[1])
    o = HEAD % ("Eppdc.Small.Double", "", '''# Two triangles joined by a bridge

The first assertion of Proposition `finite:barbell`, with systems found by
`Eppdc/Compute/gen/certs.cpp` and checked by the kernel.
''', " Compute")
    o += MASK % ("barbellSix", "barbellSix", 0x30f1, "barbellSix")
    o += "/-- Systems on `barbellSix`. -/\ndef barbellCerts : List (ℕ × ℕ) := [\n"
    o += clist(f"(0x{r[2*j+2]}, 0x{r[2*j+3]})" for j in range(int(r[1])))
    o += '''
/-- **Proposition `finite:barbell`**, first assertion: the order `a < c < e < d < b < f` of two
triangles joined by a bridge is flexible. -/
theorem barbell : BarbellStatement :=
  (checkFlexible_fin (k := 3) (by norm_num) isMask_barbellSix (L := barbellCerts)
    (by decide +kernel)).isFlexible

end Eppdc.Small
'''
else:
    g, mask, imp, thm, stmt, title, doc = {
        "ThreeTriangles": ("threeTrianglesSeven", 0x62a78, "Eppdc.Small.Barbell", "threeTriangles",
            "ThreeTrianglesStatement", "Three triangles with a common vertex",
            "**Lemma `cutsb:three-triangles`**: the order `a₁, a₂, a₃, v, b₁, b₂, b₃` of three triangles\n`aᵢ v bᵢ` with the common vertex `v` is flexible."),
        "Chain": ("chainSeven", 0xc1b46, "Eppdc.Small.ThreeTriangles", "chain", "ChainStatement",
            "The chain of three triangles",
            "**Proposition `finite:chain`**: the order `x < a < v < c < u < b < d` of the chain of three\ntriangles is flexible.")}[sys.argv[2]]
    rows = [l.split() for l in open(sys.argv[3])]
    o = HEAD % (imp, "public import Eppdc.Small.Words\n" , f'''# {title}

`{stmt}`, with systems found by `gen/words.cpp` and checked by the kernel.
''', " Compute")
    o += MASK % (g, g, mask, g)
    o += f"/-- Systems on `{g}`, each with its terminal matching. -/\ndef {thm}Certs : List (ℕ × List (List ℕ)) := [\n"
    body = []
    for r in rows:
        ws = r[2:]
        assert len(ws) == 14 and enc(ws).split(",")[0] == f"(0x{int(r[0],16):x}"
        W = ["[" + ",".join(w) + "]" for w in ws]
        body.append(f"(0x{r[0]},\n    [{', '.join(W[:7])},\n     {', '.join(W[7:])}])")
    o += clist(body)
    o += proof_for_words(thm, mask)
    o += f'''
/-- {doc} -/
theorem {thm} : {stmt} :=
  checkWords_fin (k := 4) (by norm_num) isMask_{g} {thm}Certs_ok

end Eppdc.Small
'''
sys.stdout.write(o)
