module

public import Eppdc.Joining.Continue
public import Eppdc.Matchings.Small
public import Mathlib.Tactic.FinCases

/-!
# Leaves (Lemmas `joining:leaf` and `lem:extreme`)

* `IsLeafAt D t r`: the only neighbour of `r` is `t`.
* `leaf_arms`, `leaf_arms_reverse`: Lemma `joining:leaf`.
* `IsLeafAfter E t r`: `r` is a leaf at `t` and immediately follows `t`.
* `insertLeaf b t r γ σ`: the system `Σ^γ`; `b = false` if `r` is placed after `t`, `b = true` if it
  is placed before `t`.
* `isSystem_insertLeaf`, `flexibleSet_insertLeaf`, …: Lemma `lem:extreme`, and its reversed form.
-/

@[expose] public section

namespace Eppdc.Joining

open SimpleGraph PerfMatching

universe u

variable {V : Type u} {D E : OGraph V} {t r : V} {σ : Start V → List V} {γ s : Start V}

/-- The vertex `r` is a leaf with neighbour `t`. -/
def IsLeafAt (D : OGraph V) (t r : V) : Prop := ∀ v, D.graph.Adj r v ↔ v = t

namespace IsLeafAt

theorem adj (h : IsLeafAt D t r) : D.graph.Adj r t := (h t).2 rfl

theorem ne (h : IsLeafAt D t r) : t ≠ r := h.adj.ne'

theorem mem (h : IsLeafAt D t r) : r ∈ D.verts := (D.adj_mem h.adj).1

theorem mem_nbr (h : IsLeafAt D t r) : t ∈ D.verts := (D.adj_mem h.adj).2

/-- A path with another first vertex that contains the leaf `r` ends with `tr`. -/
theorem path_eq (h : IsLeafAt D t r) {w : List V} (hc : w.IsChain D.graph.Adj) (hn : w.Nodup)
    (h0 : w.head? ≠ some r) (hr : r ∈ w) : ∃ l, w = l ++ [t, r] := by
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hr
  rcases List.eq_nil_or_concat l₁ with rfl | ⟨l, x, rfl⟩
  · simp at h0
  have e : l.concat x ++ r :: l₂ = l ++ x :: r :: l₂ := by simp
  rw [e] at hc hn ⊢
  have h1 := List.isChain_cons_cons.1 (List.isChain_split.1 hc).2
  obtain rfl : x = t := (h x).1 h1.1.symm
  cases l₂ with
  | nil => exact ⟨l, rfl⟩
  | cons y l₂ =>
    obtain rfl : y = x := (h y).1 (List.isChain_cons_cons.1 h1.2).1
    have := (List.nodup_append.1 hn).2.1
    simp at this

end IsLeafAt

/-- A word without repetition that begins and ends with the same letter has one letter. -/
theorem eq_singleton_of_last {w : List V} {v : V} (hn : w.Nodup) (h0 : w.head? = some v)
    (h1 : w.getLast? = some v) : w = [v] := by
  have e := List.eq_cons_of_mem_head? h0
  cases ht : w.tail with
  | nil => rwa [ht] at e
  | cons b l =>
    rw [ht] at e
    rw [e, List.getLast?_cons_cons] at h1
    rw [e] at hn
    exact absurd (List.mem_of_getLast? h1) (List.nodup_cons.1 hn).1

variable [DecidableEq V]

/-- **Lemma `joining:leaf` (Arms at a leaf).**  Let `r` be a leaf with neighbour `t < r`.  In every
system the arm at `r⁺` is trivial, the arm at `r⁻` is nontrivial and begins with `rt`, and there is
exactly one start with origin different from `r` whose arm contains `r`; this arm ends with `tr`. -/
theorem leaf_arms (hσ : IsSystem D σ) (hl : IsLeafAt D t r) (hlt : D.rank t < D.rank r) :
    σ (r, true) = [r] ∧ (∃ l, σ (r, false) = r :: t :: l) ∧
      ∃ s ∈ D.starts, s.1 ≠ r ∧ (∃ l, σ s = l ++ [t, r]) ∧
        ∀ s' ∈ D.starts, s'.1 ≠ r → r ∈ σ s' → s' = s := by
  have hr := hl.mem
  have h1 : σ (r, true) = [r] := arm_eq_singleton (hσ.arm (r, true) (by simpa using hr))
    fun u hu => by
      obtain rfl := (hl u).1 hu
      rw [signOK_true]; omega
  -- an arm with another origin that contains `r` ends with `tr`
  have h2 : ∀ s ∈ D.starts, s.1 ≠ r → r ∈ σ s → ∃ l, σ s = l ++ [t, r] := fun s hs hsr hm =>
    hl.path_eq (hσ.arm s hs).isChain (hσ.arm s hs).nodup
      (by rw [(hσ.arm s hs).1]; simpa using hsr) hm
  obtain ⟨a, b, hab, he⟩ := (card_filter_starts_eq_two D _).1 (hσ.term_twice r hr)
  have key : ∃ c : D.Port, c.1 ≠ (r, true) ∧
      ∀ x : D.Port, (σ x.1).getLast? = some r ↔ x.1 = (r, true) ∨ x = c := by
    have h3 := (he ⟨(r, true), hr⟩).1 (by simp [h1])
    rcases h3 with rfl | rfl
    · exact ⟨b, fun e => hab (Subtype.ext e.symm), fun x => by rw [he x, Subtype.ext_iff]⟩
    · exact ⟨a, fun e => hab (Subtype.ext e), fun x => by rw [he x, Subtype.ext_iff (a2 := ⟨(r, true), hr⟩), or_comm]⟩
  obtain ⟨c, hc, he⟩ := key
  have hcl := (he c).2 (Or.inr rfl)
  -- the arm at `r⁻` is nontrivial
  have h4 : σ (r, false) ≠ [r] := by
    intro h4
    have h5 : c = ⟨(r, false), hr⟩ :=
      (((he ⟨(r, false), hr⟩).1 (by simp [h4])).resolve_left (by simp)).symm
    have h6 := hσ.edge_twice r t hl.adj
    rw [card_starts_filter, natCard_subtype_eq_zero] at h6
    · cases h6
    · rintro ⟨⟨v, ε⟩, hv⟩ hu
      by_cases e : v = r
      · subst e
        cases ε <;> simp [h1, h4] at hu
      · obtain ⟨l, hl'⟩ := h2 (v, ε) (by simpa using hv) e hu.mem.1
        rcases (he ⟨(v, ε), hv⟩).1 (by rw [hl']; simp) with h7 | h7
        · exact e (Prod.mk.inj h7).1
        · rw [h5] at h7
          exact e (Prod.mk.inj (congrArg Subtype.val h7)).1
  have hcr : c.1.1 ≠ r := by
    intro e
    have hc' : c.1 = (r, false) := Prod.ext e (by
      by_contra h'
      exact hc (Prod.ext e (by simpa using h')))
    have harm := hσ.arm (r, false) (by simpa using hr)
    exact h4 (eq_singleton_of_last harm.nodup harm.1 (hc' ▸ hcl))
  refine ⟨h1, ?_, c.1, OGraph.mem_starts.2 c.2, hcr,
    h2 _ (OGraph.mem_starts.2 c.2) hcr (List.mem_of_getLast? hcl), fun s hs hsr hm => ?_⟩
  · have harm := hσ.arm (r, false) (by simpa using hr)
    have e := harm.eq_cons
    cases ht : (σ (r, false)).tail with
    | nil => rw [ht] at e; exact absurd e h4
    | cons b l =>
      rw [ht] at e
      have hch := harm.isChain
      rw [e] at hch
      obtain rfl := (hl b).1 (List.isChain_cons_cons.1 hch).1
      exact ⟨l, e⟩
  · obtain ⟨l, hl'⟩ := h2 s hs hsr hm
    rcases (he ⟨s, OGraph.mem_starts.1 hs⟩).1 (by rw [hl']; simp) with h7 | h7
    · exact absurd (congrArg Prod.fst h7) hsr
    · exact congrArg Subtype.val h7

/-- **Lemma `joining:leaf`, reversed**: the case `t > r`. -/
theorem leaf_arms_reverse (hσ : IsSystem D σ) (hl : IsLeafAt D t r) (hlt : D.rank r < D.rank t) :
    σ (r, false) = [r] ∧ (∃ l, σ (r, true) = r :: t :: l) ∧
      ∃ s ∈ D.starts, s.1 ≠ r ∧ (∃ l, σ s = l ++ [t, r]) ∧
        ∀ s' ∈ D.starts, s'.1 ≠ r → r ∈ σ s' → s' = s := by
  obtain ⟨h1, h2, s, hs, hsr, h3, h4⟩ := leaf_arms (D := D.reverse) hσ.reverse hl
    (by simpa using hlt)
  refine ⟨h1, h2, flipStart s, by simpa using hs, hsr, h3, fun s' hs' h5 h6 => ?_⟩
  rw [← h4 (flipStart s') (by simpa using hs') h5 (by simpa using h6), flipStart_flipStart]

/-! ### Inserting a leaf -/

/-- The vertex `r` is a leaf of `E` with neighbour `t`, and it immediately follows `t`. -/
structure IsLeafAfter (E : OGraph V) (t r : V) : Prop where
  leaf : IsLeafAt E t r
  lt : E.rank t < E.rank r
  next : ∀ v ∈ E.verts, v ≠ t → v ≠ r → E.rank v < E.rank t ∨ E.rank r < E.rank v

/-- The vertex `r` is a leaf of `E` with neighbour `t`, and it immediately precedes `t`. -/
structure IsLeafBefore (E : OGraph V) (t r : V) : Prop where
  leaf : IsLeafAt E t r
  lt : E.rank r < E.rank t
  next : ∀ v ∈ E.verts, v ≠ t → v ≠ r → E.rank v < E.rank r ∨ E.rank t < E.rank v

omit [DecidableEq V] in
theorem IsLeafBefore.reverse (H : IsLeafBefore E t r) : IsLeafAfter E.reverse t r :=
  ⟨H.leaf, by simpa using H.lt, fun v hv h1 h2 => by
    have := H.next v hv h1 h2
    simp only [OGraph.reverse_rank]; omega⟩

/-- The ordered graph `D` of Lemma `lem:extreme`: the leaf `r` is deleted. -/
abbrev delVert (E : OGraph V) (r : V) : OGraph V := E.sub (E.verts.erase r) (Finset.erase_subset _ _)

/-- The system `Σ^γ` of Lemma `lem:extreme`, for `b = false`; for `b = true` the two signs are
interchanged. -/
def insertLeaf (b : Bool) (t r : V) (γ : Start V) (σ : Start V → List V) (s : Start V) : List V :=
  if s = (r, b) then r :: σ (t, b) else if s = (t, b) then [t] else if s = (r, !b) then [r]
    else if s = γ then σ γ ++ [r] else σ s

/-- The set of the systems `Σ^α` and `Σ^β` with `Σ ∈ 𝔖`: here `γ` runs through the starts of `D`
whose arms in `Σ` end at `t`. -/
def insertLeafSet (b : Bool) (E : OGraph V) (t r : V) (𝔖 : Set (Start V → List V)) :
    Set (Start V → List V) :=
  {τ | ∃ σ ∈ 𝔖, ∃ γ : Start V, γ.1 ∈ E.verts.erase r ∧ (σ γ).getLast? = some t ∧
    τ = insertLeaf b t r γ σ}

theorem insertLeaf_reverse (b : Bool) (t r : V) (γ : Start V) (σ : Start V → List V) :
    insertLeaf b t r (flipStart γ) (σ ∘ flipStart) ∘ flipStart = insertLeaf (!b) t r γ σ := by
  have e : ∀ (s : Start V) (v : V) (c : Bool), flipStart s = (v, c) ↔ s = (v, !c) := by
    rintro ⟨x, ε⟩ v c
    cases ε <;> cases c <;> simp
  funext s
  have e' : flipStart s = flipStart γ ↔ s = γ := flipStart.injective.eq_iff
  simp only [insertLeaf, Function.comp_apply, e', flipStart_flipStart]
  simp only [e, Bool.not_not, flipStart_mk]

section Insert

/-- The renaming of `t⁻` as `r⁻`. -/
def renameStart (t r : V) (s : Start V) : Start V := if s = (t, false) then (r, false) else s

/-- The renaming as a map of ports. -/
def renamePort (hl : IsLeafAt E t r) (z : (delVert E r).Port) : E.Port :=
  ⟨renameStart t r z.1, by
    unfold renameStart
    split_ifs
    · exact hl.mem
    · exact Finset.mem_of_mem_erase z.2⟩

theorem renamePort_injective (hl : IsLeafAt E t r) : Function.Injective (renamePort hl) := by
  intro x y hxy
  have h := congrArg (fun z : E.Port => z.1) hxy
  simp only [renamePort, renameStart] at h
  have hx : x.1 ≠ (r, false) := fun e => Finset.notMem_erase r E.verts (by
    have := x.2; rwa [e] at this)
  have hy : y.1 ≠ (r, false) := fun e => Finset.notMem_erase r E.verts (by
    have := y.2; rwa [e] at this)
  split_ifs at h with h1 h2 h2
  · exact Subtype.ext (h1.trans h2.symm)
  · exact absurd h.symm hy
  · exact absurd h hx
  · exact Subtype.ext h

/-- Every start of `E` is a renamed start of `D`, or `t⁻`, or `r⁺`. -/
theorem port_cases (hl : IsLeafAt E t r) (x : E.Port) :
    (∃ z, renamePort hl z = x) ∨ x.1 = (t, false) ∨ x.1 = (r, true) := by
  obtain ⟨⟨v, ε⟩, hv⟩ := x
  by_cases h1 : v = r
  · subst h1
    cases ε
    · refine Or.inl ⟨⟨(t, false), Finset.mem_erase.2 ⟨hl.ne, hl.mem_nbr⟩⟩, Subtype.ext ?_⟩
      simp [renamePort, renameStart]
    · exact Or.inr (Or.inr rfl)
  · by_cases h2 : ((v, ε) : Start V) = (t, false)
    · exact Or.inr (Or.inl h2)
    · exact Or.inl ⟨⟨(v, ε), Finset.mem_erase.2 ⟨h1, hv⟩⟩, Subtype.ext (ite_eq_right h2)⟩

theorem renamePort_ne (hl : IsLeafAt E t r) (z : (delVert E r).Port) :
    (renamePort hl z).1 ≠ (t, false) ∧ (renamePort hl z).1 ≠ (r, true) := by
  have h1 := Finset.ne_of_mem_erase z.2
  change renameStart t r z.1 ≠ _ ∧ renameStart t r z.1 ≠ _
  unfold renameStart
  split_ifs with h
  · exact ⟨fun e => hl.ne (Prod.mk.inj e).1.symm, by simp⟩
  · exact ⟨h, fun e => h1 (congrArg Prod.fst e)⟩

variable (H : IsLeafAfter E t r)

theorem insertLeaf_r_neg : insertLeaf false t r γ σ (r, false) = r :: σ (t, false) := by
  simp [insertLeaf]

include H

theorem insertLeaf_t_neg : insertLeaf false t r γ σ (t, false) = [t] := by
  simp [insertLeaf, H.leaf.ne]

omit H in
theorem insertLeaf_r_pos : insertLeaf false t r γ σ (r, true) = [r] := by
  simp [insertLeaf]

omit H in
theorem insertLeaf_gamma (hγ : γ.1 ∈ E.verts.erase r) (hγt : γ ≠ (t, false)) :
    insertLeaf false t r γ σ γ = σ γ ++ [r] := by
  have h1 := Finset.ne_of_mem_erase hγ
  have h2 : ∀ b, γ ≠ (r, b) := fun b e => h1 (congrArg Prod.fst e)
  simp [insertLeaf, h2, hγt]

omit H in
theorem insertLeaf_other (hs : s.1 ∈ E.verts.erase r) (hst : s ≠ (t, false)) (hsγ : s ≠ γ) :
    insertLeaf false t r γ σ s = σ s := by
  have h1 := Finset.ne_of_mem_erase hs
  have h2 : ∀ b, s ≠ (r, b) := fun b e => h1 (congrArg Prod.fst e)
  simp [insertLeaf, h2, hst, hsγ]

variable (hσ : IsSystem (delVert E r) σ) (hne : σ (t, false) ≠ [t])
  (hγ : γ.1 ∈ E.verts.erase r) (hγl : (σ γ).getLast? = some t)

omit hσ in
theorem mem_erase_t : t ∈ E.verts.erase r := Finset.mem_erase.2 ⟨H.leaf.ne, H.leaf.mem_nbr⟩

include hσ hne

/-- The arm at `t⁻` does not end at `t`. -/
theorem last_t_neg : (σ (t, false)).getLast? ≠ some t := fun h =>
  hne (by
    have harm := hσ.arm (t, false) (by simpa using mem_erase_t H)
    exact eq_singleton_of_last harm.nodup harm.1 h)

include hγl in
theorem gamma_ne : γ ≠ (t, false) := fun e => last_t_neg H hσ hne (e ▸ hγl)

omit H hne in
theorem notMem_arm (z : (delVert E r).Port) : r ∉ σ z.1 := fun h =>
  Finset.notMem_erase r E.verts ((hσ.arm z.1 (OGraph.mem_starts.2 z.2)).mem_verts z.2 r h)

include hγ hγl

/-- The words of `Σ^γ` are arms. -/
theorem insertLeaf_isArm (hs : s ∈ E.starts) : IsArm E s (insertLeaf false t r γ σ s) := by
  have htm := mem_erase_t H
  have hγt := gamma_ne H hσ hne hγl
  rcases port_cases H.leaf ⟨s, OGraph.mem_starts.1 hs⟩ with ⟨z, hz⟩ | h | h
  · have hz : renameStart t r z.1 = s := congrArg (fun x : E.Port => x.1) hz
    subst hz
    unfold renameStart
    split_ifs with h1
    · rw [insertLeaf_r_neg]
      have harm := (hσ.arm (t, false) (by simpa using htm)).of_sub
      have e := harm.eq_cons
      rw [isArm_cons]
      refine ⟨rfl, ?_, harm.nodup, fun u hu => ?_⟩
      · rw [e]
        exact List.isChain_cons_cons.2 ⟨H.leaf.adj, by rw [← e]; exact harm.isChain⟩
      · rw [signOK_false]
        rw [e] at hu
        rcases List.mem_cons.1 hu with rfl | hu
        · exact H.lt
        · have := harm.sign u hu
          have h2 := H.lt
          rw [signOK_false] at this
          omega
    · by_cases h2 : z.1 = γ
      · rw [h2, insertLeaf_gamma hγ hγt]
        have harm := (hσ.arm γ (by simpa using hγ)).of_sub
        have hnot := notMem_arm hσ ⟨γ, hγ⟩
        refine harm.append hγl (by simpa using H.leaf.adj.symm) (by simp)
          (by simpa using hnot) ?_
        intro u hu
        obtain rfl : u = r := by simpa using hu
        by_cases h3 : γ.1 = t
        · obtain ⟨v, ε⟩ := γ
          obtain rfl : v = t := h3
          cases ε
          · exact absurd rfl hγt
          · rw [signOK_true]; exact H.lt
        · have h4 : t ∈ (σ γ).tail := by
            have := List.mem_of_getLast? hγl
            rw [harm.eq_cons] at this
            exact (List.mem_cons.1 this).resolve_left fun e => h3 e.symm
          have h5 := harm.sign t h4
          have h6 := H.next γ.1 (Finset.mem_of_mem_erase hγ) h3 (Finset.ne_of_mem_erase hγ)
          have h7 := H.lt
          obtain ⟨v, _ | _⟩ := γ
          · simp only [signOK_false] at h5 h6 ⊢; omega
          · simp only [signOK_true] at h5 h6 ⊢; omega
      · rw [insertLeaf_other z.2 h1 h2]
        exact (hσ.arm z.1 (OGraph.mem_starts.2 z.2)).of_sub
  · have h : s = (t, false) := h
    subst h
    rw [insertLeaf_t_neg H]; exact IsArm.singleton _
  · have h : s = (r, true) := h
    subst h
    rw [insertLeaf_r_pos]; exact IsArm.singleton _

/-- The arms of `Σ^γ` at the renamed starts have the terminal vertices of the arms of `Σ`, except
that the arm at `γ` ends at `r`. -/
theorem insertLeaf_last (z : (delVert E r).Port) :
    (insertLeaf false t r γ σ (renamePort H.leaf z).1).getLast? =
      if z.1 = γ then some r else (σ z.1).getLast? := by
  have hγt := gamma_ne H hσ hne hγl
  change (insertLeaf false t r γ σ (renameStart t r z.1)).getLast? = _
  unfold renameStart
  by_cases h1 : z.1 = (t, false)
  · rw [ite_eq_left h1, insertLeaf_r_neg, ite_eq_right fun e => hγt (e.symm.trans h1), h1]
    have harm := hσ.arm (t, false) (by simpa using mem_erase_t H)
    rw [harm.eq_cons, List.getLast?_cons_cons]
  · rw [ite_eq_right h1]
    by_cases h2 : z.1 = γ
    · rw [ite_eq_left h2, h2, insertLeaf_gamma hγ hγt]; simp
    · rw [ite_eq_right h2, insertLeaf_other z.2 h1 h2]

/-- The edges of the arms of `Σ^γ` at the renamed starts. -/
theorem insertLeaf_edge (z : (delVert E r).Port) (u v : V) :
    UsesEdge (insertLeaf false t r γ σ (renamePort H.leaf z).1) u v ↔ UsesEdge (σ z.1) u v ∨
      ((z.1 = γ ∨ z.1 = (t, false)) ∧ ((u = t ∧ v = r) ∨ (u = r ∧ v = t))) := by
  have hγt := gamma_ne H hσ hne hγl
  change UsesEdge (insertLeaf false t r γ σ (renameStart t r z.1)) u v ↔ _
  unfold renameStart
  by_cases h1 : z.1 = (t, false)
  · rw [ite_eq_left h1, insertLeaf_r_neg, h1]
    have harm := hσ.arm (t, false) (by simpa using mem_erase_t H)
    rw [harm.eq_cons, usesEdge_cons_cons]
    simp only [or_true, true_and]
    tauto
  · rw [ite_eq_right h1]
    by_cases h2 : z.1 = γ
    · rw [h2, insertLeaf_gamma hγ hγt, usesEdge_concat_of_last hγl]
      simp
    · rw [insertLeaf_other z.2 h1 h2]
      simp [h1, h2]

/-- **Lemma `lem:extreme` (i) (Inserting a leaf).**  If `Σ` is a system on `D` whose arm at `t⁻` is
nontrivial and `γ` is a start whose arm in `Σ` ends at `t`, then `Σ^γ` is a system on `E` (called `G`
in the paper). -/
theorem isSystem_insertLeaf : IsSystem E (insertLeaf false t r γ σ) := by
  have hγt := gamma_ne H hσ hne hγl
  have hinj := renamePort_injective H.leaf
  have hlast := insertLeaf_last H hσ hne hγ hγl
  have hgam : (renamePort H.leaf ⟨γ, hγ⟩).1 = γ := ite_eq_right hγt
  have hlr : ∀ z : (delVert E r).Port, (σ z.1).getLast? ≠ some r := fun z h =>
    notMem_arm hσ z (List.mem_of_getLast? h)
  refine ⟨fun s hs => insertLeaf_isArm H hσ hne hγ hγl hs, fun u v huv => ?_, fun v hv => ?_⟩
  · rw [card_filter_starts_eq_two]
    by_cases hrt : (u = t ∧ v = r) ∨ (u = r ∧ v = t)
    · refine ⟨renamePort H.leaf ⟨γ, hγ⟩, renamePort H.leaf ⟨(t, false), mem_erase_t H⟩,
        fun e => hγt (congrArg (fun x : (delVert E r).Port => x.1) (hinj e)), fun x => ?_⟩
      rcases port_cases H.leaf x with ⟨z, rfl⟩ | h | h
      · rw [insertLeaf_edge H hσ hne hγ hγl, hinj.eq_iff, hinj.eq_iff, Subtype.ext_iff,
          Subtype.ext_iff]
        simp only [hrt, and_true]
        refine or_iff_right fun h => notMem_arm hσ z ?_
        rcases hrt with ⟨-, rfl⟩ | ⟨rfl, -⟩
        · exact h.mem.2
        · exact h.mem.1
      · refine iff_of_false (by rw [h, insertLeaf_t_neg H]; simp) ?_
        rintro (rfl | rfl) <;> exact (renamePort_ne H.leaf _).1 h
      · refine iff_of_false (by rw [h, insertLeaf_r_pos]; simp) ?_
        rintro (rfl | rfl) <;> exact (renamePort_ne H.leaf _).2 h
    · have hD : (delVert E r).graph.Adj u v := by
        refine ⟨huv, Finset.mem_erase.2 ⟨?_, (E.adj_mem huv).1⟩,
          Finset.mem_erase.2 ⟨?_, (E.adj_mem huv).2⟩⟩
        · rintro rfl; exact hrt (Or.inr ⟨rfl, (H.leaf v).1 huv⟩)
        · rintro rfl; exact hrt (Or.inl ⟨(H.leaf u).1 huv.symm, rfl⟩)
      obtain ⟨a, b, hab, he⟩ := (card_filter_starts_eq_two _ _).1 (hσ.edge_twice u v hD)
      refine ⟨renamePort H.leaf a, renamePort H.leaf b, fun e => hab (hinj e), fun x => ?_⟩
      rcases port_cases H.leaf x with ⟨z, rfl⟩ | h | h
      · rw [insertLeaf_edge H hσ hne hγ hγl, hinj.eq_iff, hinj.eq_iff, ← he z]
        simp [hrt]
      · refine iff_of_false (by rw [h, insertLeaf_t_neg H]; simp) ?_
        rintro (rfl | rfl) <;> exact (renamePort_ne H.leaf _).1 h
      · refine iff_of_false (by rw [h, insertLeaf_r_pos]; simp) ?_
        rintro (rfl | rfl) <;> exact (renamePort_ne H.leaf _).2 h
  · rw [card_filter_starts_eq_two]
    by_cases h1 : v = r
    · subst h1
      refine ⟨renamePort H.leaf ⟨γ, hγ⟩, ⟨(v, true), hv⟩,
        fun e => (renamePort_ne H.leaf _).2 (congrArg Subtype.val e), fun x => ?_⟩
      rcases port_cases H.leaf x with ⟨z, rfl⟩ | h | h
      · rw [hlast, hinj.eq_iff, Subtype.ext_iff, Subtype.ext_iff]
        simp only [(renamePort_ne H.leaf z).2, or_false]
        split_ifs with h
        · simp [h]
        · simp [h, hlr z]
      · refine iff_of_false (by rw [h, insertLeaf_t_neg H]; simpa using H.leaf.ne) ?_
        rintro (rfl | rfl)
        · exact (renamePort_ne H.leaf _).1 h
        · cases (Prod.mk.inj h).2
      · refine iff_of_true (by rw [h, insertLeaf_r_pos]; simp) (Or.inr (Subtype.ext h))
    · obtain ⟨a, b, hab, he⟩ := (card_filter_starts_eq_two _ _).1
        (hσ.term_twice v (Finset.mem_erase.2 ⟨h1, hv⟩))
      by_cases h2 : v = t
      · subst h2
        -- the other start whose arm ends at `t`
        obtain ⟨δ, hδ, he'⟩ : ∃ δ : (delVert E r).Port, δ.1 ≠ γ ∧
            ∀ z : (delVert E r).Port, (σ z.1).getLast? = some v ↔ z.1 = γ ∨ z = δ := by
          rcases (he ⟨γ, hγ⟩).1 hγl with rfl | rfl
          · exact ⟨b, fun e => hab (Subtype.ext e.symm), fun z => by
              rw [he z, Subtype.ext_iff]⟩
          · exact ⟨a, fun e => hab (Subtype.ext e), fun z => by
              rw [he z, or_comm, Subtype.ext_iff]⟩
        refine ⟨renamePort H.leaf δ, ⟨(v, false), hv⟩,
          fun e => (renamePort_ne H.leaf _).1 (congrArg Subtype.val e), fun x => ?_⟩
        rcases port_cases H.leaf x with ⟨z, rfl⟩ | h | h
        · rw [hlast, hinj.eq_iff, Subtype.ext_iff (a2 := ⟨(v, false), hv⟩)]
          simp only [(renamePort_ne H.leaf z).1, or_false]
          split_ifs with h
          · refine iff_of_false (by simpa using H.leaf.ne.symm) fun e => hδ (e ▸ h)
          · rw [he' z]; simp [h]
        · exact iff_of_true (by rw [h, insertLeaf_t_neg H]; simp) (Or.inr (Subtype.ext h))
        · refine iff_of_false (by rw [h, insertLeaf_r_pos]; simpa using H.leaf.ne.symm) ?_
          rintro (rfl | rfl)
          · exact (renamePort_ne H.leaf _).2 h
          · cases (Prod.mk.inj h).2
      · refine ⟨renamePort H.leaf a, renamePort H.leaf b, fun e => hab (hinj e), fun x => ?_⟩
        rcases port_cases H.leaf x with ⟨z, rfl⟩ | h | h
        · rw [hlast, hinj.eq_iff, hinj.eq_iff, ← he z]
          split_ifs with h
          · rw [h, hγl]
            refine iff_of_false ?_ ?_
            · simpa using Ne.symm h1
            · simpa using Ne.symm h2
          · rfl
        · refine iff_of_false (by rw [h, insertLeaf_t_neg H]; simpa using Ne.symm h2) ?_
          rintro (rfl | rfl) <;> exact (renamePort_ne H.leaf _).1 h
        · refine iff_of_false (by rw [h, insertLeaf_r_pos]; simpa using Ne.symm h1) ?_
          rintro (rfl | rfl) <;> exact (renamePort_ne H.leaf _).2 h

omit H hσ hne hγ hγl in
/-- **Lemma `lem:extreme` (i), last assertion.**  The arm of `Σ^γ` at `r⁻` is nontrivial. -/
theorem insertLeaf_r_neg_ne (h : σ (t, false) ≠ []) : insertLeaf false t r γ σ (r, false) ≠ [r] := by
  rw [insertLeaf_r_neg]; simpa using h

end Insert

/-- The two starts of `E` outside the renamed starts of `D` have a perfect matching. -/
theorem nonempty_matching_compl (hl : IsLeafAt E t r) :
    Nonempty (PerfMatching {x // ¬ x ∈ Set.range (renamePort hl)}) := by
  let x₁ : E.Port := ⟨(t, false), hl.mem_nbr⟩
  let x₂ : E.Port := ⟨(r, true), hl.mem⟩
  have h₁ : ¬ x₁ ∈ Set.range (renamePort hl) := by
    rintro ⟨z, hz⟩; exact (renamePort_ne hl z).1 (congrArg Subtype.val hz)
  have h₂ : ¬ x₂ ∈ Set.range (renamePort hl) := by
    rintro ⟨z, hz⟩; exact (renamePort_ne hl z).2 (congrArg Subtype.val hz)
  refine PerfMatching.nonempty_of_even_natCard ?_
  have : Nat.card {x // ¬ x ∈ Set.range (renamePort hl)} = 2 := by
    refine Nat.card_eq_two_iff.2 ⟨⟨x₁, h₁⟩, ⟨x₂, h₂⟩, fun e => ?_, Set.eq_univ_of_forall ?_⟩
    · have := congrArg (fun x => x.1.1.2) e
      cases this
    · rintro ⟨x, hx⟩
      rcases port_cases hl x with h | h | h
      · exact absurd h hx
      · exact Or.inl (Subtype.ext (Subtype.ext h))
      · exact Or.inr (Subtype.ext (Subtype.ext h))
  rw [this]; exact even_two

/-- The terminal matching of `Σ^γ`: here `δ` is the other start whose arm in `Σ` ends at `t`. -/
theorem insertLeaf_matching (H : IsLeafAfter E t r) (hσ : IsSystem (delVert E r) σ)
    (hne : σ (t, false) ≠ [t]) {c d : (delVert E r).Port} (hc : (σ c.1).getLast? = some t)
    (hcd : hσ.terminalMatching.mate c = d) :
    let A := (isSystem_insertLeaf H hσ hne c.2 hc).terminalMatching
    A.mate (renamePort H.leaf c) = ⟨(r, true), H.leaf.mem⟩ ∧
      A.mate (renamePort H.leaf d) = ⟨(t, false), H.leaf.mem_nbr⟩ ∧
      ∀ z, z ≠ c → z ≠ d →
        A.mate (renamePort H.leaf z) = renamePort H.leaf (hσ.terminalMatching.mate z) := by
  intro A
  have hlast := insertLeaf_last H hσ hne c.2 hc
  have hdc : d ≠ c := hcd ▸ hσ.terminalMatching.mate_ne c
  have hd : (σ d.1).getLast? = some t := by rw [← hcd, hσ.getLast?_mate, hc]
  refine ⟨?_, ?_, fun z hz hz' => ?_⟩
  · refine (IsSystem.mate_eq_iff _).2
      ⟨fun e => (renamePort_ne H.leaf c).2 (congrArg Subtype.val e).symm, ?_⟩
    rw [hlast, ite_eq_left rfl, insertLeaf_r_pos]; rfl
  · refine (IsSystem.mate_eq_iff _).2
      ⟨fun e => (renamePort_ne H.leaf d).1 (congrArg Subtype.val e).symm, ?_⟩
    rw [hlast, ite_eq_right fun e => hdc (Subtype.ext e), insertLeaf_t_neg H, hd]; rfl
  · have h1 : hσ.terminalMatching.mate z ≠ c := fun e =>
      hz' (by rw [← hcd, ← e, PerfMatching.mate_mate])
    refine (IsSystem.mate_eq_iff _).2
      ⟨fun e => hσ.terminalMatching.mate_ne z (renamePort_injective H.leaf e), ?_⟩
    rw [hlast, hlast, ite_eq_right fun e => h1 (Subtype.ext e),
      ite_eq_right fun e => hz (Subtype.ext e), hσ.getLast?_mate]

/-- **Lemma `lem:extreme` (ii) (Inserting a leaf).**  If `𝔖` is a flexible set of systems on `D`
whose arms at `t⁻` are nontrivial, then the set of the systems `Σ^α` and `Σ^β` with `Σ ∈ 𝔖` is
flexible. -/
theorem flexibleSet_insertLeaf (H : IsLeafAfter E t r) {𝔖 : Set (Start V → List V)}
    (h𝔖 : FlexibleSet (delVert E r) 𝔖) (hne : ∀ σ ∈ 𝔖, σ (t, false) ≠ [t]) :
    FlexibleSet E (insertLeafSet false E t r 𝔖) := by
  classical
  constructor
  · rintro _ ⟨σ, hσ, γ, hγ, hγl, rfl⟩
    exact isSystem_insertLeaf H (h𝔖.1 σ hσ) (hne σ hσ) hγ hγl
  · intro M
    obtain ⟨_, ⟨σ, hσ𝔖, rfl⟩, hA⟩ := exists_reopen_closes_of_embedding
      (renamePort_injective H.leaf) ((flexibleSet_iff h𝔖.1).1 h𝔖)
      (nonempty_matching_compl H.leaf) M
    have hσ := h𝔖.1 σ hσ𝔖
    have hn := hne σ hσ𝔖
    -- the two starts whose arms end at `t`
    obtain ⟨a, _, -, he⟩ := (card_filter_starts_eq_two _ _).1 (hσ.term_twice t (mem_erase_t H))
    have ha : (σ a.1).getLast? = some t := (he a).2 (Or.inl rfl)
    obtain ⟨b, hab⟩ : ∃ b, hσ.terminalMatching.mate a = b := ⟨_, rfl⟩
    have hba : hσ.terminalMatching.mate b = a := by rw [← hab, PerfMatching.mate_mate]
    have hb : (σ b.1).getLast? = some t := by rw [← hab, hσ.getLast?_mate, ha]
    have hne' : b ≠ a := hab ▸ hσ.terminalMatching.mate_ne a
    let x₁ : E.Port := ⟨(r, true), H.leaf.mem⟩
    let x₂ : E.Port := ⟨(t, false), H.leaf.mem_nbr⟩
    have hx : x₁ ≠ x₂ := fun e => by cases congrArg (fun x : E.Port => x.1.2) e
    let i := renamePort H.leaf
    have hi : Function.Injective i := renamePort_injective H.leaf
    have hi₁ : ∀ z, i z ≠ x₁ := fun z e => (renamePort_ne H.leaf z).2 (congrArg Subtype.val e)
    have hi₂ : ∀ z, i z ≠ x₂ := fun z e => (renamePort_ne H.leaf z).1 (congrArg Subtype.val e)
    let j : Fin 4 → E.Port := ![i a, i b, x₁, x₂]
    have hj : Function.Injective j := by
      intro k l hkl
      have h1 := hi.ne hne'
      fin_cases k <;> fin_cases l <;> first
        | rfl
        | exact absurd hkl (by
            simp [j, h1, h1.symm, hi₁, hi₂, (hi₁ _).symm, (hi₂ _).symm, hx, hx.symm])
    have hjr : ∀ x, x ∈ Set.range j ↔ Reopened i hσ.terminalMatching a x := by
      intro x
      have hr : x ∈ Set.range j ↔ x = i a ∨ x = i b ∨ x = x₁ ∨ x = x₂ := by
        simp only [j, Set.mem_range, Fin.exists_fin_succ, eq_comm (b := x)]
        simp
      rw [hr]
      rcases port_cases H.leaf x with ⟨z, hz⟩ | h | h
      · obtain rfl : i z = x := hz
        rw [reopened_apply_iff hi, hab]
        simp [hi₁, hi₂, hi.eq_iff]
      · have h : x = x₂ := Subtype.ext h
        refine iff_of_true (by simp [h]) (reopened_of_notMem_range ?_)
        rintro ⟨z, hz⟩; exact hi₂ z (hz.trans h)
      · have h : x = x₁ := Subtype.ext h
        refine iff_of_true (by simp [h]) (reopened_of_notMem_range ?_)
        rintro ⟨z, hz⟩; exact hi₁ z (hz.trans h)
    let Bα : PerfMatching (Fin 4) := ⟨![2, 3, 0, 1], by decide, by decide⟩
    let Bβ : PerfMatching (Fin 4) := ⟨![3, 2, 1, 0], by decide, by decide⟩
    have hB : Bα ≠ Bβ := fun e => by
      have := congrArg (fun B : PerfMatching (Fin 4) => B.mate 0) e
      exact absurd this (by decide)
    obtain ⟨B, hB, hc⟩ := hA a j hj hjr {Bα, Bβ}
      (flexible_of_card_four (by simp) (Or.inl rfl) (Or.inr rfl) hB)
    rcases hB with rfl | rfl
    · have hs := isSystem_insertLeaf H hσ hn a.2 ha
      obtain ⟨m1, m2, m3⟩ := insertLeaf_matching H hσ hn ha hab
      refine ⟨_, ⟨σ, hσ𝔖, a.1, a.2, ha, rfl⟩, (hs.closes_iff M).1 (hc _ (fun k => ?_)
        fun z hz hz' => m3 z hz (hab ▸ hz'))⟩
      fin_cases k
      · exact m1
      · exact m2
      · exact (PerfMatching.mate_eq_comm _).1 m1
      · exact (PerfMatching.mate_eq_comm _).1 m2
    · have hs := isSystem_insertLeaf H hσ hn b.2 hb
      obtain ⟨m1, m2, m3⟩ := insertLeaf_matching H hσ hn hb hba
      refine ⟨_, ⟨σ, hσ𝔖, b.1, b.2, hb, rfl⟩, (hs.closes_iff M).1 (hc _ (fun k => ?_)
        fun z hz hz' => m3 z (hab ▸ hz') hz)⟩
      fin_cases k
      · exact m2
      · exact m1
      · exact (PerfMatching.mate_eq_comm _).1 m1
      · exact (PerfMatching.mate_eq_comm _).1 m2

/-- A larger set of systems is flexible. -/
theorem flexibleSet_mono {𝔖 𝔗 : Set (Start V → List V)} (h : FlexibleSet D 𝔖) (hst : 𝔖 ⊆ 𝔗)
    (h𝔗 : ∀ σ ∈ 𝔗, IsSystem D σ) : FlexibleSet D 𝔗 :=
  ⟨h𝔗, fun M => let ⟨σ, hσ, hc⟩ := h.2 M; ⟨σ, hst hσ, hc⟩⟩

/-- **Lemma `lem:extreme` (ii), the case of all systems.**  If the set of all systems on `D` with a
nontrivial arm at `t⁻` is flexible, then so is the set of all systems on `E` with a nontrivial arm
at `r⁻`. -/
theorem flexibleSet_insertLeaf_all (H : IsLeafAfter E t r)
    (h : FlexibleSet (delVert E r) {σ | IsSystem (delVert E r) σ ∧ σ (t, false) ≠ [t]}) :
    FlexibleSet E {σ | IsSystem E σ ∧ σ (r, false) ≠ [r]} := by
  have h1 := flexibleSet_insertLeaf H h fun σ hσ => hσ.2
  refine flexibleSet_mono h1 (fun τ hτ => ⟨h1.1 τ hτ, ?_⟩) fun σ hσ => hσ.1
  obtain ⟨σ, hσ, γ, -, -, rfl⟩ := hτ
  exact insertLeaf_r_neg_ne (hσ.1.arm (t, false) (by simpa using mem_erase_t H)).ne_nil

/-- **Lemma `lem:extreme` (ii), last assertion**: the order of `E` is flexible. -/
theorem isFlexible_insertLeaf (H : IsLeafAfter E t r)
    (h : FlexibleSet (delVert E r) {σ | IsSystem (delVert E r) σ ∧ σ (t, false) ≠ [t]}) :
    IsFlexible E := (flexibleSet_insertLeaf_all H h).isFlexible

/-- The remark after `lem:extreme`: if `t` is a leaf of `D` whose neighbour is smaller than `t`,
then it suffices that the order of `D` is flexible. -/
theorem isFlexible_insertLeaf_of_leaf (H : IsLeafAfter E t r) {t' : V}
    (hl : IsLeafAt (delVert E r) t' t) (hlt : E.rank t' < E.rank t)
    (h : IsFlexible (delVert E r)) : IsFlexible E := by
  refine isFlexible_insertLeaf H (flexibleSet_mono (isFlexible_iff_flexibleSet.1 h)
    (fun σ hσ => ⟨hσ, ?_⟩) fun σ hσ => hσ.1)
  obtain ⟨-, ⟨l, e⟩, -⟩ := leaf_arms hσ hl hlt
  rw [e]; simp

/-! ### The reversed form -/

/-- **Lemma `lem:extreme` (i), reversed**: `r` is placed immediately before `t`. -/
theorem isSystem_insertLeaf_before (H : IsLeafBefore E t r) (hσ : IsSystem (delVert E r) σ)
    (hne : σ (t, true) ≠ [t]) (hγ : γ.1 ∈ E.verts.erase r) (hγl : (σ γ).getLast? = some t) :
    IsSystem E (insertLeaf true t r γ σ) := by
  have h := isSystem_insertLeaf (γ := flipStart γ) (σ := σ ∘ flipStart) H.reverse hσ.reverse hne
    hγ (by simpa using hγl)
  have h' := h.reverse
  rwa [OGraph.reverse_reverse, insertLeaf_reverse] at h'

/-- **Lemma `lem:extreme` (ii), reversed**: `r` is placed immediately before `t`, and the arms at
`t⁺` are nontrivial. -/
theorem flexibleSet_insertLeaf_before (H : IsLeafBefore E t r) {𝔖 : Set (Start V → List V)}
    (h𝔖 : FlexibleSet (delVert E r) 𝔖) (hne : ∀ σ ∈ 𝔖, σ (t, true) ≠ [t]) :
    FlexibleSet E (insertLeafSet true E t r 𝔖) := by
  have h1 := flexibleSet_insertLeaf H.reverse (𝔖 := (· ∘ flipStart) '' 𝔖) h𝔖.reverse (by
    rintro _ ⟨σ, hσ, rfl⟩
    exact hne σ hσ)
  have h2 := h1.reverse
  rw [OGraph.reverse_reverse] at h2
  refine flexibleSet_mono h2 ?_ ?_
  · rintro _ ⟨_, ⟨_, ⟨σ, hσ, rfl⟩, γ, hγ, hγl, rfl⟩, rfl⟩
    refine ⟨σ, hσ, flipStart γ, hγ, hγl, ?_⟩
    have := insertLeaf_reverse false t r (flipStart γ) σ
    rw [flipStart_flipStart] at this
    exact this
  · rintro _ ⟨σ, hσ, γ, hγ, hγl, rfl⟩
    exact isSystem_insertLeaf_before H (h𝔖.1 σ hσ) (hne σ hσ) hγ hγl

/-- **Lemma `lem:extreme` (ii), reversed, the case of all systems.** -/
theorem flexibleSet_insertLeaf_before_all (H : IsLeafBefore E t r)
    (h : FlexibleSet (delVert E r) {σ | IsSystem (delVert E r) σ ∧ σ (t, true) ≠ [t]}) :
    FlexibleSet E {σ | IsSystem E σ ∧ σ (r, true) ≠ [r]} := by
  have h1 := flexibleSet_insertLeaf_before H h fun σ hσ => hσ.2
  refine flexibleSet_mono h1 (fun τ hτ => ⟨h1.1 τ hτ, ?_⟩) fun σ hσ => hσ.1
  obtain ⟨σ, hσ, γ, -, -, rfl⟩ := hτ
  have h2 := (hσ.1.arm (t, true) (by
    simpa using Finset.mem_erase.2 ⟨H.leaf.ne, H.leaf.mem_nbr⟩)).ne_nil
  simpa [insertLeaf] using h2

/-- **Lemma `lem:extreme` (ii), reversed, last assertion.** -/
theorem isFlexible_insertLeaf_before (H : IsLeafBefore E t r)
    (h : FlexibleSet (delVert E r) {σ | IsSystem (delVert E r) σ ∧ σ (t, true) ≠ [t]}) :
    IsFlexible E := (flexibleSet_insertLeaf_before_all H h).isFlexible

/-- The remark after `lem:extreme`, reversed: if `t` is a leaf of `D` whose neighbour is greater
than `t`, then it suffices that the order of `D` is flexible. -/
theorem isFlexible_insertLeaf_before_of_leaf (H : IsLeafBefore E t r) {t' : V}
    (hl : IsLeafAt (delVert E r) t' t) (hlt : E.rank t < E.rank t')
    (h : IsFlexible (delVert E r)) : IsFlexible E := by
  refine isFlexible_insertLeaf_before H (flexibleSet_mono (isFlexible_iff_flexibleSet.1 h)
    (fun σ hσ => ⟨hσ, ?_⟩) fun σ hσ => hσ.1)
  obtain ⟨-, ⟨l, e⟩, -⟩ := leaf_arms_reverse hσ hl hlt
  rw [e]; simp

end Eppdc.Joining
