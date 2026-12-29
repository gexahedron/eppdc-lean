module

public import Eppdc.Joining.Sub
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators

/-!
# Continued paths and transport along `F`-words

* `continueFamily`: the family `Z` of Lemma `joining:continue`.
* `continueFamily_closes`: Lemma `joining:continue` (i) for families of paths.
* `continueFamily_edge_card`: Lemma `joining:continue` (ii).
* `continueFamily_last_card`: the numbers of members that end at a given vertex.
* `spanExtend`: the family `Π_s = W_s Λ_{π(s)}` of Lemma `joining:transport`.
* `isSystem_spanExtend`, `sysCloses_spanExtend`: Lemma `joining:transport`.
* `isArm_spanExtend`: the arm hypothesis of this lemma from betweenness.
-/

@[expose] public section

namespace Eppdc.Joining

open SimpleGraph PerfMatching

universe u

variable {V : Type u}

/-! ### Continuing a path through a link -/

section Continue

variable {S₁ S₂ : Type*} {P : S₁ → List V} {Q : S₂ → List V} {p₁ q₁ : S₁} {p₂ : S₂}
  {X : List V} {u v a b : V}

open Classical in
/-- The family `Z` of Lemma `joining:continue`: the member at `q₁` is `X`, the other members at
the remaining ports are those of `P` and `Q`. -/
noncomputable def continueFamily (P : S₁ → List V) (Q : S₂ → List V) (p₁ : S₁) (p₂ : S₂)
    (q₁ : S₁) (X : List V) : LinkPorts p₁ p₂ → List V
  | Sum.inl x => if x.1 = q₁ then X else P x.1
  | Sum.inr y => Q y.1

theorem continueFamily_inl_eq (x : {x // x ≠ p₁}) (h : x.1 = q₁) :
    continueFamily P Q p₁ p₂ q₁ X (Sum.inl x) = X := ite_eq_left h

theorem continueFamily_inl_ne (x : {x // x ≠ p₁}) (h : x.1 ≠ q₁) :
    continueFamily P Q p₁ p₂ q₁ X (Sum.inl x) = P x.1 := ite_eq_right h

theorem continueFamily_at (hq : q₁ ≠ p₁) :
    continueFamily P Q p₁ p₂ q₁ X (Sum.inl ⟨q₁, hq⟩) = X := ite_eq_left rfl

@[simp] theorem continueFamily_inr (y : {y // y ≠ p₂}) :
    continueFamily P Q p₁ p₂ q₁ X (Sum.inr y) = Q y.1 := rfl

/-- **Lemma `joining:continue` (i) (Continuing a path through a link).**  Let `P` and `Q` be
paired families of paths, let `q₁` be the port paired with `p₁` in `A(P)`, let no vertex other
than the terminal vertex of `P_{p₁}` be terminal in both families, and let `X` have the terminal
vertex of `Q_{p₂}`.  Then the family `Z` is paired, and `A(Z)` closes `M` iff `A(P) ∪ A(Q)`
closes `M ∪ {{p₁, p₂}}`. -/
theorem continueFamily_closes (hP : Paired fun s => (P s).getLast?)
    (hQ : Paired fun s => (Q s).getLast?) (hq : hP.matching.mate p₁ = q₁)
    (hu : ∀ s₁ s₂, (P s₁).getLast? = (Q s₂).getLast? → (P s₁).getLast? = (P p₁).getLast?)
    (hX : X.getLast? = (Q p₂).getLast?) :
    ∃ hZ : Paired fun z => (continueFamily P Q p₁ p₂ q₁ X z).getLast?,
      ∀ M : PerfMatching (LinkPorts p₁ p₂),
        hZ.matching.Closes M ↔ (hP.matching.sum hQ.matching).Closes (addLink M) := by
  have hz : IsContinuation (fun s => (P s).getLast?) (fun s => (Q s).getLast?) p₁ p₂
      (hP.matching.mate p₁) (fun z => (continueFamily P Q p₁ p₂ q₁ X z).getLast?) := by
    rw [hq]
    refine ⟨fun x hx => ?_, fun x hx => ?_, fun y => rfl⟩
    · rw [continueFamily_inl_eq x hx, hX]
    · rw [continueFamily_inl_ne x hx]
  exact ⟨paired_continue hP hQ hu hz, fun M => continue_closes_iff hP hQ hu hz _⟩

/-- Counting over the remaining ports. -/
theorem natCard_linkPorts [Finite S₁] [Finite S₂] (f : S₁ → Prop) (g : S₂ → Prop)
    (z : LinkPorts p₁ p₂ → Prop) (hq : q₁ ≠ p₁) (c : Prop)
    (hinr : ∀ y, z (Sum.inr y) ↔ g y.1)
    (hne : ∀ x : {x // x ≠ p₁}, x.1 ≠ q₁ → (z (Sum.inl x) ↔ f x.1))
    (h₁ : f p₁ ↔ c)
    (hcq : c → f q₁) (hzc : c → (z (Sum.inl ⟨q₁, hq⟩) ↔ g p₂))
    (hznc : ¬ c → (z (Sum.inl ⟨q₁, hq⟩) ↔ f q₁ ∨ g p₂)) (hfg : ¬ c → ¬ (f q₁ ∧ g p₂)) :
    Nat.card {x // z x} + Nat.card {_b : Bool // c} = Nat.card {x // f x} + Nat.card {y // g y} := by
  classical
  have := Fintype.ofFinite S₁
  have := Fintype.ofFinite S₂
  simp only [natCard_subtype_eq_sum]
  rw [Fintype.sum_sum_type, Fintype.sum_eq_add_sum_subtype_ne (fun x => if f x then 1 else 0) p₁,
    Fintype.sum_eq_add_sum_subtype_ne (fun y => if g y then 1 else 0) p₂,
    Fintype.sum_eq_add_sum_subtype_ne
      (fun x : {x // x ≠ p₁} => if z (Sum.inl x) then 1 else 0) ⟨q₁, hq⟩,
    Fintype.sum_eq_add_sum_subtype_ne
      (fun x : {x // x ≠ p₁} => if f x.1 then 1 else 0) ⟨q₁, hq⟩]
  have e1 : ∑ y : {y // y ≠ p₂}, (if z (Sum.inr y) then 1 else 0) =
      ∑ y : {y // y ≠ p₂}, (if g y.1 then 1 else 0) :=
    Finset.sum_congr rfl fun y _ => by simp only [hinr]
  have e2 : ∑ x : {x : {x // x ≠ p₁} // x ≠ ⟨q₁, hq⟩}, (if z (Sum.inl x.1) then 1 else 0) =
      ∑ x : {x : {x // x ≠ p₁} // x ≠ ⟨q₁, hq⟩}, (if f x.1.1 then 1 else 0) :=
    Finset.sum_congr rfl fun x _ => by
      simp only [hne x.1 fun h => x.2 (Subtype.ext h)]
  rw [e1, e2]
  by_cases hc : c
  · simp only [hc, h₁, hcq hc, hzc hc, ite_true, Fintype.sum_bool]
    omega
  · have hz := hznc hc
    have hf := hfg hc
    simp only [hc, h₁, ite_false, Fintype.sum_bool]
    by_cases h1 : f q₁ <;> by_cases h2 : g p₂ <;>
      simp only [hz, h1, h2, or_true, or_false, ite_true, ite_false, and_true, not_true]
        at hf ⊢ <;> omega

/-- The numbers of members of the families that end at a vertex `v`: the two incidences of `P`
at the terminal vertex of `P_{p₁}` disappear. -/
theorem continueFamily_last_card [Finite S₁] [Finite S₂] (hq : q₁ ≠ p₁)
    (hu : (P q₁).getLast? = (P p₁).getLast?) (hX : X.getLast? = (Q p₂).getLast?) (v : V) :
    Nat.card {z // (continueFamily P Q p₁ p₂ q₁ X z).getLast? = some v} +
        Nat.card {_b : Bool // (P p₁).getLast? = some v} =
      Nat.card {x // (P x).getLast? = some v} + Nat.card {y // (Q y).getLast? = some v} := by
  refine natCard_linkPorts (q₁ := q₁) (fun x => (P x).getLast? = some v)
    (fun y => (Q y).getLast? = some v) _ hq _ (fun _ => Iff.rfl)
    (fun x hx => by rw [continueFamily_inl_ne x hx]) Iff.rfl (fun h => hu.trans h)
    (fun _ => by rw [continueFamily_at, hX]) (fun h => ?_) fun h h' => h (hu ▸ h'.1)
  rw [continueFamily_at, hX, hu]
  exact (or_iff_right h).symm

/-- **Lemma `joining:continue` (ii).**  Suppose that `P_{p₁}` is the trivial path `u`, that
`Q_{p₂}` begins at `u`, that `P_{q₁}` ends at `u`, that `P_{q₁}` and `Q_{p₂}` have only the vertex
`u` in common, and that `X = P_{q₁} Q_{p₂}`.  Then the number of members of `Z` through an edge
`ab` is the sum of the numbers of members of `P` and of `Q` through `ab`. -/
theorem continueFamily_edge_card [Finite S₁] [Finite S₂] (hq : q₁ ≠ p₁) (hp : P p₁ = [u])
    (hQ : (Q p₂).head? = some u) (hPq : (P q₁).getLast? = some u)
    (hcom : ∀ x ∈ P q₁, x ∈ Q p₂ → x = u) (hX : X = P q₁ ++ (Q p₂).tail) (hab : a ≠ b) :
    Nat.card {z // UsesEdge (continueFamily P Q p₁ p₂ q₁ X z) a b} =
      Nat.card {x // UsesEdge (P x) a b} + Nat.card {y // UsesEdge (Q y) a b} := by
  have h := natCard_linkPorts (p₁ := p₁) (p₂ := p₂) (q₁ := q₁) (fun x => UsesEdge (P x) a b)
    (fun y => UsesEdge (Q y) a b) (fun z => UsesEdge (continueFamily P Q p₁ p₂ q₁ X z) a b) hq
    False (fun _ => Iff.rfl) (fun x hx => by rw [continueFamily_inl_ne x hx]) (by simp [hp])
    False.elim False.elim (fun _ => ?_) fun _ h' => ?_
  · simpa using h
  · rw [continueFamily_at, hX, usesEdge_append_of_last hPq,
      ← List.eq_cons_of_mem_head? hQ]
  · obtain ⟨h1, h2⟩ := h'.1.mem
    obtain ⟨h3, h4⟩ := h'.2.mem
    exact hab ((hcom a h1 h3).trans (hcom b h2 h4).symm)

end Continue

/-! ### Transport along `F`-words -/

section Transport

variable [DecidableEq V] {D : OGraph V} {F : SimpleGraph V} {hF : F ≤ D.graph}

/-- The family `Π_s = W_s Λ_{π(s)}` of Lemma `joining:transport`. -/
def spanExtend (S : SpanWords D) (Λ : Start V → List V) (s : Start V) : List V :=
  if h : s.1 ∈ D.verts then S.word s ++ (Λ (S.perm ⟨s, h⟩).1).tail else []

theorem spanExtend_apply (S : SpanWords D) (Λ : Start V → List V) (s : D.Port) :
    spanExtend S Λ s.1 = S.word s.1 ++ (Λ (S.perm s).1).tail := dite_eq_left s.2

/-- A start with a trivial `F`-word keeps its path. -/
theorem spanExtend_of_trivial (S : SpanWords D) {Λ : Start V → List V} {s : Start V}
    (hs : s.1 ∈ D.verts) (h : S.word s = [s.1]) (hΛ : (Λ s).head? = some s.1) :
    spanExtend S Λ s = Λ s := by
  rw [spanExtend_apply S Λ ⟨s, hs⟩, S.perm_of_trivial ⟨s, hs⟩ h, h]
  exact (List.eq_cons_of_mem_head? hΛ).symm

theorem getLast?_spanExtend (S : SpanWords D) {Λ : Start V → List V}
    (hΛ : ∀ s : D.Port, (Λ s.1).head? = some s.1.1) (s : D.Port) :
    (spanExtend S Λ s.1).getLast? = (Λ (S.perm s).1).getLast? := by
  rw [spanExtend_apply, getLast?_append_of_last (S.last_eq s),
    ← List.eq_cons_of_mem_head? (hΛ (S.perm s))]

theorem usesEdge_spanExtend (S : SpanWords D) {Λ : Start V → List V}
    (hΛ : ∀ s : D.Port, (Λ s.1).head? = some s.1.1) (s : D.Port) (u v : V) :
    UsesEdge (spanExtend S Λ s.1) u v ↔
      UsesEdge (S.word s.1) u v ∨ UsesEdge (Λ (S.perm s).1) u v := by
  rw [spanExtend_apply, usesEdge_append_of_last (S.last_eq s),
    ← List.eq_cons_of_mem_head? (hΛ (S.perm s))]

omit [DecidableEq V] in
/-- An arm at a start all of whose neighbours lie on the other side is trivial. -/
theorem arm_eq_singleton {s : Start V} {w : List V} (harm : IsArm D s w)
    (h : ∀ u, D.graph.Adj s.1 u → ¬ SignOK D s u) : w = [s.1] := by
  have e := harm.eq_cons
  cases ht : w.tail with
  | nil => rwa [ht] at e
  | cons b l =>
    have hc := harm.isChain
    rw [e, ht] at hc
    exact absurd (harm.sign b (by rw [ht]; simp)) (h b (List.isChain_cons_cons.1 hc).1)

/-- A start all of whose neighbours lie on the other side has a trivial word. -/
theorem spanWord_eq_singleton (S : SpanWords D) {s : Start V} (hs : s.1 ∈ D.verts)
    (h : ∀ u, D.graph.Adj s.1 u → ¬ SignOK D s u) : S.word s = [s.1] :=
  arm_eq_singleton (S.arm ⟨s, hs⟩) h

/-- **Lemma `joining:transport` (Transport along `F`-words), first part.**  Let `W_s` and `π` be
the `F`-words and the `F`-permutation of `D`, and let `Λ` be a family of words such that `Λ_s`
begins at the origin of `s`, every edge outside `F` lies on exactly two of them, no edge of `F`
lies on any of them, and every vertex is the terminal vertex of exactly two of them.  If every
`Π_s = W_s Λ_{π(s)}` is an arm at `s`, then `Π` is a system on `D`. -/
theorem isSystem_spanExtend (S : SpanWords (D.restrict F hF)) {Λ : Start V → List V}
    (hhead : ∀ s ∈ D.starts, (Λ s).head? = some s.1)
    (hedge : ∀ u v, D.graph.Adj u v → ¬ F.Adj u v →
      (D.starts.filter fun s => UsesEdge (Λ s) u v).card = 2)
    (hedgeF : ∀ s ∈ D.starts, ∀ u v, F.Adj u v → ¬ UsesEdge (Λ s) u v)
    (hterm : ∀ v ∈ D.verts, (D.starts.filter fun s => (Λ s).getLast? = some v).card = 2)
    (harm : ∀ s ∈ D.starts, IsArm D s (spanExtend S Λ s)) :
    IsSystem D (spanExtend S Λ) := by
  have hh : ∀ s : (D.restrict F hF).Port, (Λ s.1).head? = some s.1.1 := fun s =>
    hhead s.1 (OGraph.mem_starts.2 s.2)
  refine ⟨harm, fun u v huv => ?_, fun v hv => ?_⟩
  · by_cases hf : F.Adj u v
    · rw [← S.isSystem.edge_twice u v hf]
      refine congrArg Finset.card (Finset.filter_congr fun s hs => ?_)
      rw [usesEdge_spanExtend S hh ⟨s, OGraph.mem_starts.1 hs⟩]
      exact or_iff_left (hedgeF _ (OGraph.mem_starts.2 (S.perm _).2) u v hf)
    · rw [← hedge u v huv hf, card_starts_filter, card_starts_filter]
      refine Nat.card_congr (S.perm.subtypeEquiv fun s => ?_)
      rw [usesEdge_spanExtend S hh s]
      exact or_iff_right fun h => hf ((S.arm s).adj_of_usesEdge h)
  · rw [← hterm v hv, card_starts_filter, card_starts_filter]
    refine Nat.card_congr (S.perm.subtypeEquiv fun s => ?_)
    rw [getLast?_spanExtend S hh s]

/-- **Lemma `joining:transport`, second part.**  The family `Π` closes `M` iff `Λ` closes
`π(M)`. -/
theorem sysCloses_spanExtend (S : SpanWords (D.restrict F hF)) {Λ : Start V → List V}
    (hhead : ∀ s ∈ D.starts, (Λ s).head? = some s.1) (M : PerfMatching D.Port) :
    SysCloses D (spanExtend S Λ) M ↔ SysCloses D Λ (M.map S.perm) :=
  (sysCloses_map (D := D) (D' := D) S.perm (fun s => (getLast?_spanExtend S (fun s =>
    hhead s.1 (OGraph.mem_starts.2 s.2)) s).symm) M).symm

/-- The hypothesis on arms in Lemma `joining:transport` from betweenness (Lemma `lem:zigzag`):
at a trivial `F`-word the path `Λ_s` has to be an arm, and after a word that ends with `ab` the
path `Λ_{π(s)}` has to be a path whose other vertices lie strictly between `a` and `b`. -/
theorem isArm_spanExtend (S : SpanWords (D.restrict F hF)) {Λ : Start V → List V} (s : D.Port)
    (hhead : ∀ s ∈ D.starts, (Λ s).head? = some s.1)
    (h1 : S.word s.1 = [s.1.1] → IsArm D s.1 (Λ s.1))
    (h2 : ∀ l a b, S.word s.1 = l ++ [a, b] → (Λ (S.perm s).1).IsChain D.graph.Adj ∧
      (Λ (S.perm s).1).Nodup ∧ ∀ u ∈ (Λ (S.perm s).1).tail, Btw D a b u) :
    IsArm D s.1 (spanExtend S Λ s.1) := by
  have e := List.eq_cons_of_mem_head? (hhead _ (OGraph.mem_starts.2 (S.perm s).2))
  rcases (S.arm s).trivial_or with h | ⟨l, a, b, h⟩
  · rw [spanExtend_of_trivial S s.2 h (hhead _ (OGraph.mem_starts.2 s.2))]
    exact h1 h
  · rw [show spanExtend S Λ s.1 = _ from spanExtend_apply S Λ s]
    obtain ⟨hc, hn, hb⟩ := h2 l a b h
    rw [e] at hc hn
    refine (S.isArm_append s hc hn (fun h' => ?_) fun l' a' b' h' => ?_).1
    · rw [h] at h'
      have := congrArg List.length h'
      simp at this
    · obtain ⟨-, h''⟩ := List.append_inj' (h.symm.trans h') (by simp)
      simp only [List.cons.injEq, and_true] at h''
      obtain ⟨rfl, rfl⟩ := h''
      exact hb

end Transport

end Eppdc.Joining
