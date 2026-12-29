module

public import Eppdc.Branch

/-!
# Assembling a relaxed system from continued paths

* `IsRelAssembly`: the version of `Eppdc.Branch.IsAssembly` for relaxed systems, in which the starts
  are indexed by a bijection `e : I ≃ E.Port`.
* `family`: the family of words on the starts that belongs to a family of words on the indices.
* `IsRelAssembly.isRelaxedSystem`: the family is a relaxed system.
-/

@[expose] public section

namespace Eppdc.Sweep

open Eppdc SimpleGraph PerfMatching Joining Branch

universe u

variable {V : Type u} [DecidableEq V]

/-- The family of words on the starts of `E` that belongs to a family of words on the indices. -/
def family {E : OGraph V} {I : Type*} (e : I ≃ E.Port) (word : I → List V) (s : Start V) : List V :=
  if h : s.1 ∈ E.verts then word (e.symm ⟨s, h⟩) else []

theorem family_apply {E : OGraph V} {I : Type*} (e : I ≃ E.Port) (word : I → List V) (i : I) :
    family e word (e i).1 = word i := by
  have h : (e i).1.1 ∈ E.verts := (e i).2
  rw [family, dite_eq_left h]
  exact congrArg word (e.symm_apply_apply i)

/-- The conditions under which the words `first i`, some of which are continued by the paths
`cont c`, form a relaxed system.  The path `cont c` continues the word at the index `own c`. -/
structure IsRelAssembly (E : OGraph V) (free : Set (Start V)) {I C : Type*} (e : I ≃ E.Port)
    (first : I → List V) (cont : C → List V) (own : C → I) (word : I → List V) : Prop where
  own_inj : Function.Injective own
  first_path : ∀ i, IsPathFrom E (e i).1.1 (first i)
  first_sign : ∀ i, (e i).1 ∉ free → ∀ y ∈ (first i).tail, SignOK E (e i).1 y
  join : ∀ c, ∃ z, (first (own c)).getLast? = some z ∧ IsPathFrom E z (cont c)
  disj : ∀ c, ∀ y ∈ (cont c).tail, y ∉ first (own c)
  sign : ∀ c, (e (own c)).1 ∉ free → ∀ y ∈ (cont c).tail, SignOK E (e (own c)).1 y
  edge : ∀ a b, E.graph.Adj a b → ExTwo fun t : I ⊕ C => UsesEdge (Sum.elim first cont t) a b
  term : ∀ z ∈ E.verts, ExTwo fun t : I ⊕ C =>
    (Sum.elim first cont t).getLast? = some z ∧ ∀ c, t ≠ Sum.inl (own c)
  eq_cont : ∀ c, word (own c) = first (own c) ++ (cont c).tail
  eq_first : ∀ i, (∀ c, own c ≠ i) → word i = first i

namespace IsRelAssembly

variable {E : OGraph V} {free : Set (Start V)} {I C : Type*} {e : I ≃ E.Port} {first : I → List V}
  {cont : C → List V} {own : C → I} {word : I → List V}

omit [DecidableEq V] in
theorem last_own (h : IsRelAssembly E free e first cont own word) (c : C) :
    (word (own c)).getLast? = (cont c).getLast? := by
  obtain ⟨x, h1, h2⟩ := h.join c
  rw [h.eq_cont, getLast?_append_tail h1 h2.1]

omit [DecidableEq V] in
theorem path (h : IsRelAssembly E free e first cont own word) (i : I) :
    IsPathFrom E (e i).1.1 (word i) := by
  classical
  by_cases hs : ∃ c, own c = i
  · obtain ⟨c, rfl⟩ := hs
    obtain ⟨x, h1, h2⟩ := h.join c
    have h3 := h.first_path (own c)
    have h4 := h2.nodup
    rw [h2.eq_cons] at h4
    rw [h.eq_cont]
    refine ⟨?_, isChain_append_of_last h1 h3.isChain (by rw [← h2.eq_cons]; exact h2.isChain), ?_⟩
    · rw [h3.eq_cons]; rfl
    · exact List.nodup_append.2 ⟨h3.nodup, (List.nodup_cons.1 h4).2,
        fun a ha b hb hab => h.disj c b hb (hab ▸ ha)⟩
  · push Not at hs
    rw [h.eq_first i hs]; exact h.first_path i

omit [DecidableEq V] in
theorem isArm (h : IsRelAssembly E free e first cont own word) (i : I) (hi : (e i).1 ∉ free) :
    IsArm E (e i).1 (word i) := by
  classical
  have h0 := h.path i
  refine ⟨h0.1, h0.2.1, h0.2.2, fun y hy => ?_⟩
  by_cases hs : ∃ c, own c = i
  · obtain ⟨c, rfl⟩ := hs
    have h3 := h.first_path (own c)
    rw [h.eq_cont, List.tail_append_of_ne_nil (by rw [h3.eq_cons]; simp)] at hy
    rcases List.mem_append.1 hy with hy | hy
    · exact h.first_sign _ hi y hy
    · exact h.sign c hi y hy
  · push Not at hs
    rw [h.eq_first i hs] at hy
    exact h.first_sign i hi y hy

/-- The assembled family is a relaxed system. -/
theorem isRelaxedSystem (h : IsRelAssembly E free e first cont own word) :
    IsRelaxedSystem E free (family e word) := by
  classical
  have hcases : ∀ i, (∃ c, own c = i) ∨ ∀ c, own c ≠ i := fun s => by
    by_cases hs : ∃ c, own c = s
    · exact Or.inl hs
    · push Not at hs; exact Or.inr hs
  have hs : ∀ s ∈ E.starts, ∃ i, (e i).1 = s := fun s hs =>
    ⟨e.symm ⟨s, OGraph.mem_starts.1 hs⟩, by rw [Equiv.apply_symm_apply]⟩
  refine ⟨fun s h1 h2 => ?_, fun s h1 h2 => ?_, fun a b hab => ?_, fun x hx => ?_⟩
  · obtain ⟨i, rfl⟩ := hs s h1
    rw [family_apply]; exact h.isArm i h2
  · obtain ⟨i, rfl⟩ := hs s h1
    rw [family_apply]; exact h.path i
  · rw [← exTwo_port_iff]
    refine (h.edge a b hab).of_map (fun t => e (Sum.elim id own t)) ?_ ?_ ?_
    · rintro (s | c) ht
      · change UsesEdge (family e word (e s).1) a b
        rw [family_apply]
        rcases hcases s with ⟨c, rfl⟩ | hs
        · rw [h.eq_cont]; exact UsesEdge.append_right ht
        · rw [h.eq_first s hs]; exact ht
      · obtain ⟨x, h1, h2⟩ := h.join c
        change UsesEdge (family e word (e (own c)).1) a b
        rw [family_apply, h.eq_cont, usesEdge_append_tail h1 h2.1]
        exact Or.inr ht
    · intro s hs
      obtain ⟨s, rfl⟩ := e.surjective s
      rw [family_apply] at hs
      rcases hcases s with ⟨c, rfl⟩ | hs'
      · obtain ⟨x, h1, h2⟩ := h.join c
        rw [h.eq_cont, usesEdge_append_tail h1 h2.1] at hs
        rcases hs with hs | hs
        · exact ⟨Sum.inl (own c), hs, rfl⟩
        · exact ⟨Sum.inr c, hs, rfl⟩
      · rw [h.eq_first s hs'] at hs
        exact ⟨Sum.inl s, hs, rfl⟩
    · have hno : ∀ c, UsesEdge (first (own c)) a b → ¬ UsesEdge (cont c) a b := by
        intro c h1 h2
        obtain ⟨x, h3, h4⟩ := h.join c
        have h5 : ∀ y ∈ cont c, y ∈ first (own c) → y = x := fun y hy hy' => by
          rw [h4.eq_cons] at hy
          rcases List.mem_cons.1 hy with rfl | hy
          · rfl
          · exact absurd hy' (h.disj c y hy)
        exact hab.ne ((h5 a h2.mem.1 h1.mem.1).trans (h5 b h2.mem.2 h1.mem.2).symm)
      rintro (s | c) (s' | c') h1 h2 e'
      · exact congrArg Sum.inl (e.injective e')
      · obtain rfl : s = own c' := e.injective e'
        exact absurd h2 (hno c' h1)
      · obtain rfl : own c = s' := e.injective e'
        exact absurd h1 (hno c h2)
      · exact congrArg Sum.inr (h.own_inj (e.injective e'))
  · rw [← exTwo_port_iff]
    refine (h.term x hx).of_map (fun t => e (Sum.elim id own t)) ?_ ?_ ?_
    · rintro (s | c) ⟨h1, h2⟩
      · change (family e word (e s).1).getLast? = _
        rw [family_apply, h.eq_first s fun c e => h2 c (by rw [e])]
        exact h1
      · change (family e word (e (own c)).1).getLast? = _
        rw [family_apply, h.last_own]; exact h1
    · intro s hs
      obtain ⟨s, rfl⟩ := e.surjective s
      rw [family_apply] at hs
      rcases hcases s with ⟨c, rfl⟩ | hs'
      · rw [h.last_own] at hs
        exact ⟨Sum.inr c, ⟨hs, by simp⟩, rfl⟩
      · rw [h.eq_first s hs'] at hs
        exact ⟨Sum.inl s, ⟨hs, fun c e => hs' c (Sum.inl_injective e).symm⟩, rfl⟩
    · rintro (s | c) (s' | c') ⟨h1, h1'⟩ ⟨h2, h2'⟩ e'
      · exact congrArg Sum.inl (e.injective e')
      · obtain rfl : s = own c' := e.injective e'
        exact absurd rfl (h1' c')
      · obtain rfl : own c = s' := e.injective e'
        exact absurd rfl (h2' c)
      · exact congrArg Sum.inr (h.own_inj (e.injective e'))

end IsRelAssembly

end Eppdc.Sweep
