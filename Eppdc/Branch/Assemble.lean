module

public import Eppdc.Branch.Links

/-!
# Assembling a system from continued arms

* `ExTwo p`: exactly two elements have the property `p`.
* `isSystem_of_cont`: a family of arms, some of which are continued by further paths, is a system
  if the first parts and the continuations together use every edge twice and if exactly two of the
  paths that are not continued end at every vertex.  This is the common part of the verifications
  in `lem:bridge`, `branch:composition` and `lem:glue`.
-/

@[expose] public section

namespace Eppdc.Branch

open Eppdc SimpleGraph PerfMatching Joining

universe u

/-! ### Exactly two elements -/

/-- Exactly two elements have the property `p`. -/
def ExTwo {T : Type*} (p : T → Prop) : Prop := ∃ x y, x ≠ y ∧ ∀ t, p t ↔ t = x ∨ t = y

theorem exTwo_iff_natCard {T : Type*} {p : T → Prop} : ExTwo p ↔ Nat.card {t // p t} = 2 := by
  rw [Nat.card_eq_two_iff]
  constructor
  · rintro ⟨x, y, hxy, h⟩
    refine ⟨⟨x, (h x).2 (Or.inl rfl)⟩, ⟨y, (h y).2 (Or.inr rfl)⟩,
      fun e => hxy (congrArg Subtype.val e), Set.eq_univ_of_forall fun t => ?_⟩
    rcases (h t.1).1 t.2 with e | e
    · exact Or.inl (Subtype.ext e)
    · exact Or.inr (Subtype.ext e)
  · rintro ⟨x, y, hxy, h⟩
    refine ⟨x.1, y.1, fun e => hxy (Subtype.ext e), fun t => ⟨fun ht => ?_, ?_⟩⟩
    · have : (⟨t, ht⟩ : {t // p t}) ∈ ({x, y} : Set _) := by rw [h]; trivial
      rcases this with e | e
      · exact Or.inl (congrArg Subtype.val e)
      · exact Or.inr (congrArg Subtype.val e)
    · rintro (rfl | rfl)
      · exact x.2
      · exact y.2

theorem ExTwo.congr {T : Type*} {p q : T → Prop} (h : ExTwo p) (hpq : ∀ t, q t ↔ p t) :
    ExTwo q := by
  obtain ⟨x, y, hxy, h⟩ := h
  exact ⟨x, y, hxy, fun t => (hpq t).trans (h t)⟩

/-- Exactly two elements are transported along a map that is injective on them. -/
theorem ExTwo.of_map {T S : Type*} {p : T → Prop} {q : S → Prop} (h : ExTwo p) (f : T → S)
    (h1 : ∀ t, p t → q (f t)) (h2 : ∀ s, q s → ∃ t, p t ∧ f t = s)
    (h3 : ∀ t t', p t → p t' → f t = f t' → t = t') : ExTwo q := by
  obtain ⟨x, y, hxy, h⟩ := h
  have hx := (h x).2 (Or.inl rfl)
  have hy := (h y).2 (Or.inr rfl)
  refine ⟨f x, f y, fun e => hxy (h3 _ _ hx hy e), fun s => ⟨fun hs => ?_, ?_⟩⟩
  · obtain ⟨t, ht, rfl⟩ := h2 s hs
    exact ((h t).1 ht).imp (congrArg f) (congrArg f)
  · rintro (rfl | rfl)
    · exact h1 _ hx
    · exact h1 _ hy

theorem ExTwo.eq_or_eq {T : Type*} {p : T → Prop} (h : ExTwo p) {x y t : T} (hx : p x) (hy : p y)
    (hxy : x ≠ y) (ht : p t) : t = x ∨ t = y := by
  obtain ⟨a, b, -, h⟩ := h
  have hx := (h x).1 hx
  have hy := (h y).1 hy
  have ht := (h t).1 ht
  aesop

variable {V : Type u}

theorem exTwo_port_iff {D : OGraph V} {p : Start V → Prop} [DecidablePred p] :
    ExTwo (fun s : D.Port => p s.1) ↔ (D.starts.filter p).card = 2 :=
  (card_filter_starts_eq_two D p).symm

/-! ### Paths -/

section Paths

variable {D : OGraph V} {v a b x : V} {w q : List V} {s : Start V}

theorem _root_.Eppdc.IsPathFrom.head? (h : IsPathFrom D v w) : w.head? = some v := h.1

theorem _root_.Eppdc.IsPathFrom.isChain (h : IsPathFrom D v w) : w.IsChain D.graph.Adj := h.2.1

theorem _root_.Eppdc.IsPathFrom.nodup (h : IsPathFrom D v w) : w.Nodup := h.2.2

theorem _root_.Eppdc.IsPathFrom.eq_cons (h : IsPathFrom D v w) : w = v :: w.tail :=
  List.eq_cons_of_mem_head? h.1

theorem _root_.Eppdc.IsPathFrom.notMem_tail (h : IsPathFrom D v w) : v ∉ w.tail := by
  have := h.nodup
  rw [h.eq_cons] at this
  exact (List.nodup_cons.1 this).1

theorem _root_.Eppdc.IsPathFrom.mem_verts (h : IsPathFrom D v w) (hv : v ∈ D.verts) :
    ∀ u ∈ w, u ∈ D.verts :=
  mem_verts_of_isChain h.isChain fun x hx => by
    rw [h.1] at hx
    obtain rfl : v = x := by simpa using hx
    exact hv

/-- An arm is a path from its origin. -/
theorem isPathFrom_of_isArm (h : IsArm D s w) : IsPathFrom D s.1 w := ⟨h.1, h.2.1, h.2.2.1⟩

/-- A nontrivial path does not end at its first vertex. -/
theorem _root_.Eppdc.IsPathFrom.last_ne (h : IsPathFrom D v w) (hl : 2 ≤ w.length) :
    w.getLast? ≠ some v := fun e => by
  rw [eq_singleton_of_last h.nodup h.1 e] at hl
  simp at hl

theorem getLast?_append_tail (h : w.getLast? = some b) (hq : q.head? = some b) :
    (w ++ q.tail).getLast? = q.getLast? := by
  rw [getLast?_append_of_last h, ← List.eq_cons_of_mem_head? hq]

theorem usesEdge_append_tail (h : w.getLast? = some b) (hq : q.head? = some b) (u v : V) :
    UsesEdge (w ++ q.tail) u v ↔ UsesEdge w u v ∨ UsesEdge q u v := by
  rw [usesEdge_append_of_last h, ← List.eq_cons_of_mem_head? hq]

end Paths

/-! ### Continued arms -/

variable [DecidableEq V]

/-- The conditions under which arms of `E`, some of which are continued by further paths, form a
system.  The first part of the arm at `s` is `first s`; the paths `cont c`, for `c : C`, continue
the arms at the different starts `own c`. -/
structure IsAssembly (E : OGraph V) {C : Type*} (first : Start V → List V) (cont : C → List V)
    (own : C → E.Port) (σ : Start V → List V) : Prop where
  own_inj : Function.Injective own
  first_arm : ∀ s : E.Port, IsArm E s.1 (first s.1)
  join : ∀ c, ∃ x, (first (own c).1).getLast? = some x ∧ IsPathFrom E x (cont c)
  disj : ∀ c, ∀ y ∈ (cont c).tail, y ∉ first (own c).1
  sign : ∀ c, ∀ y ∈ (cont c).tail, SignOK E (own c).1 y
  edge : ∀ a b, E.graph.Adj a b →
    ExTwo fun t : E.Port ⊕ C => UsesEdge (Sum.elim (fun s => first s.1) cont t) a b
  term : ∀ x ∈ E.verts, ExTwo fun t : E.Port ⊕ C =>
    (Sum.elim (fun s => first s.1) cont t).getLast? = some x ∧ ∀ c, t ≠ Sum.inl (own c)
  eq_cont : ∀ c, σ (own c).1 = first (own c).1 ++ (cont c).tail
  eq_first : ∀ s : E.Port, (∀ c, own c ≠ s) → σ s.1 = first s.1

namespace IsAssembly

variable {E : OGraph V} {C : Type*} {first : Start V → List V} {cont : C → List V}
  {own : C → E.Port} {σ : Start V → List V}

omit [DecidableEq V] in
theorem last_own (h : IsAssembly E first cont own σ) (c : C) :
    (σ (own c).1).getLast? = (cont c).getLast? := by
  obtain ⟨x, h1, h2⟩ := h.join c
  rw [h.eq_cont, getLast?_append_tail h1 h2.1]

omit [DecidableEq V] in
theorem first_prefix (h : IsAssembly E first cont own σ) (s : E.Port) : first s.1 <+: σ s.1 := by
  by_cases hs : ∃ c, own c = s
  · obtain ⟨c, rfl⟩ := hs
    rw [h.eq_cont]; exact List.prefix_append _ _
  · push Not at hs
    rw [h.eq_first s hs]

theorem isSystem (h : IsAssembly E first cont own σ) : IsSystem E σ := by
  classical
  have hcases : ∀ s : E.Port, (∃ c, own c = s) ∨ ∀ c, own c ≠ s := fun s => by
    by_cases hs : ∃ c, own c = s
    · exact Or.inl hs
    · push Not at hs; exact Or.inr hs
  refine ⟨fun s hs => ?_, fun a b hab => ?_, fun x hx => ?_⟩
  · rcases hcases ⟨s, OGraph.mem_starts.1 hs⟩ with ⟨c, hc⟩ | hs'
    · obtain rfl : (own c).1 = s := congrArg Subtype.val hc
      obtain ⟨x, h1, h2⟩ := h.join c
      rw [h.eq_cont]
      refine (h.first_arm _).append h1 (by rw [← h2.eq_cons]; exact h2.isChain) ?_ (h.disj c)
        (h.sign c)
      have := h2.nodup
      rw [h2.eq_cons] at this
      exact (List.nodup_cons.1 this).2
    · rw [h.eq_first ⟨s, OGraph.mem_starts.1 hs⟩ hs']
      exact h.first_arm ⟨s, OGraph.mem_starts.1 hs⟩
  · rw [← exTwo_port_iff]
    refine (h.edge a b hab).of_map (Sum.elim id own) ?_ ?_ ?_
    · rintro (s | c) ht
      · rcases hcases s with ⟨c, rfl⟩ | hs
        · change UsesEdge (σ (own c).1) a b
          rw [h.eq_cont]; exact UsesEdge.append_right ht
        · change UsesEdge (σ s.1) a b
          rw [h.eq_first s hs]; exact ht
      · obtain ⟨x, h1, h2⟩ := h.join c
        change UsesEdge (σ (own c).1) a b
        rw [h.eq_cont, usesEdge_append_tail h1 h2.1]
        exact Or.inr ht
    · intro s hs
      rcases hcases s with ⟨c, rfl⟩ | hs'
      · obtain ⟨x, h1, h2⟩ := h.join c
        rw [h.eq_cont, usesEdge_append_tail h1 h2.1] at hs
        rcases hs with hs | hs
        · exact ⟨Sum.inl (own c), hs, rfl⟩
        · exact ⟨Sum.inr c, hs, rfl⟩
      · rw [h.eq_first s hs'] at hs
        exact ⟨Sum.inl s, hs, rfl⟩
    · -- an edge does not lie both on a first part and on its continuation
      have hno : ∀ c, UsesEdge (first (own c).1) a b → ¬ UsesEdge (cont c) a b := by
        intro c h1 h2
        obtain ⟨x, h3, h4⟩ := h.join c
        have h5 : ∀ y ∈ cont c, y ∈ first (own c).1 → y = x := fun y hy hy' => by
          rw [h4.eq_cons] at hy
          rcases List.mem_cons.1 hy with rfl | hy
          · rfl
          · exact absurd hy' (h.disj c y hy)
        exact hab.ne ((h5 a h2.mem.1 h1.mem.1).trans (h5 b h2.mem.2 h1.mem.2).symm)
      rintro (s | c) (s' | c') h1 h2 e
      · exact congrArg Sum.inl e
      · obtain rfl : s = own c' := e
        exact absurd h2 (hno c' h1)
      · obtain rfl : own c = s' := e
        exact absurd h1 (hno c h2)
      · exact congrArg Sum.inr (h.own_inj e)
  · rw [← exTwo_port_iff]
    refine (h.term x hx).of_map (Sum.elim id own) ?_ ?_ ?_
    · rintro (s | c) ⟨h1, h2⟩
      · change (σ s.1).getLast? = _
        rw [h.eq_first s fun c e => h2 c (by rw [e])]
        exact h1
      · change (σ (own c).1).getLast? = _
        rw [h.last_own]; exact h1
    · intro s hs
      rcases hcases s with ⟨c, rfl⟩ | hs'
      · rw [h.last_own] at hs
        exact ⟨Sum.inr c, ⟨hs, by simp⟩, rfl⟩
      · rw [h.eq_first s hs'] at hs
        exact ⟨Sum.inl s, ⟨hs, fun c e => hs' c (Sum.inl_injective e).symm⟩, rfl⟩
    · rintro (s | c) (s' | c') ⟨h1, h1'⟩ ⟨h2, h2'⟩ e
      · exact congrArg Sum.inl e
      · obtain rfl : s = own c' := e
        exact absurd rfl (h1' c')
      · obtain rfl : own c = s' := e
        exact absurd rfl (h2' c)
      · exact congrArg Sum.inr (h.own_inj e)

end IsAssembly

omit [DecidableEq V] in
/-- The family of continued arms exists. -/
theorem exists_assembled {E : OGraph V} {C : Type*} (first : Start V → List V) (cont : C → List V)
    {own : C → E.Port} (hinj : Function.Injective own) :
    ∃ σ : Start V → List V, (∀ c, σ (own c).1 = first (own c).1 ++ (cont c).tail) ∧
      ∀ s : E.Port, (∀ c, own c ≠ s) → σ s.1 = first s.1 := by
  classical
  refine ⟨fun s => if h : ∃ c, (own c).1 = s then first s ++ (cont h.choose).tail else first s,
    fun c => ?_, fun s hs => ?_⟩
  · have h : ∃ c', (own c').1 = (own c).1 := ⟨c, rfl⟩
    have h1 : h.choose = c := hinj (Subtype.ext h.choose_spec)
    simp only [dite_eq_left h, h1]
  · exact dite_eq_right fun ⟨c, hc⟩ => hs c (Subtype.ext hc)

end Eppdc.Branch
