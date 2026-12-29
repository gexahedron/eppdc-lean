module

public import Eppdc.SubDefs
public import Eppdc.Systems.Spans
public import Eppdc.Matchings.Paired
public import Eppdc.Matchings.Reopen
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Ordered subgraphs: basic library

* `OGraph.sub`: edges, vertices, ranks, arms; `sub_sub`, `reverse_sub`, `sameOrder_sub`.
* `IsArm.of_sub`, `isArm_sub_iff`: arms of an induced ordered subgraph.
* `finite_port`: an ordered graph has finitely many starts.
* `card_starts_filter`: counting starts by means of `Nat.card`.
* `FamCloses`, `famCloses_map`: the relation of `SysCloses` for families with any set of ports.
-/

@[expose] public section

namespace Eppdc.Joining

open SimpleGraph

universe u

variable {V : Type u} {D D' : OGraph V} {W W' : Finset V} {s : Start V} {w : List V}
  {a b x v : V}

/-! ### Ordered subgraphs -/

@[simp] theorem sub_adj (hW : W ⊆ D.verts) :
    (D.sub W hW).graph.Adj a b ↔ D.graph.Adj a b ∧ a ∈ W ∧ b ∈ W := Iff.rfl

@[simp] theorem sub_verts (hW : W ⊆ D.verts) : (D.sub W hW).verts = W := rfl

@[simp] theorem sub_rank (hW : W ⊆ D.verts) : (D.sub W hW).rank = D.rank := rfl

@[simp] theorem signOK_sub (hW : W ⊆ D.verts) : SignOK (D.sub W hW) s x ↔ SignOK D s x := Iff.rfl

@[simp] theorem btw_sub (hW : W ⊆ D.verts) : Btw (D.sub W hW) a b x ↔ Btw D a b x := Iff.rfl

theorem mem_starts_sub (hW : W ⊆ D.verts) : s ∈ (D.sub W hW).starts ↔ s.1 ∈ W := by simp

/-- Two ordered graphs with the same graph, vertices and rank are equal. -/
theorem ograph_ext (h1 : ∀ u v, D.graph.Adj u v ↔ D'.graph.Adj u v) (h2 : D.verts = D'.verts)
    (h3 : D.rank = D'.rank) : D = D' := by
  cases D; cases D'
  obtain rfl : _ = _ := SimpleGraph.ext (funext fun u => funext fun v => propext (h1 u v))
  cases h2; cases h3; rfl

/-- An induced subgraph of an induced subgraph is an induced subgraph. -/
theorem sub_sub (hW : W ⊆ D.verts) (hW' : W' ⊆ (D.sub W hW).verts) :
    (D.sub W hW).sub W' hW' = D.sub W' (hW'.trans hW) :=
  ograph_ext (fun u v => by
    have h1 : ∀ {x}, x ∈ W' → x ∈ W := fun h => hW' h
    simp only [sub_adj]; exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h1 h.2.1, h1 h.2.2⟩, h.2⟩⟩)
    rfl rfl

/-- The subgraph induced on all vertices. -/
theorem sub_self : D.sub D.verts subset_rfl = D :=
  ograph_ext (fun _ _ => ⟨fun h => h.1, fun h => ⟨h, D.adj_mem h⟩⟩) rfl rfl

/-- The induced ordered subgraph depends only on the set. -/
theorem sub_congr (h : W = W') (hW : W ⊆ D.verts) : D.sub W hW = D.sub W' (h ▸ hW) := by
  subst h; rfl

/-- Reversal commutes with taking induced subgraphs. -/
theorem reverse_sub (hW : W ⊆ D.verts) :
    (D.sub W hW).reverse = D.reverse.sub W (by simpa using hW) := rfl

/-- An induced subgraph of `OGraph.induce G W r`. -/
theorem sub_induce {G : SimpleGraph V} {r : V → ℤ} {hr : Set.InjOn r W} (h : W' ⊆ W) :
    (OGraph.induce G W r hr).sub W' h = OGraph.induce G W' r (hr.mono (by exact_mod_cast h)) :=
  ograph_ext (fun _ _ => ⟨fun h' => ⟨h'.1.1, h'.2⟩, fun h' => ⟨⟨h'.1, h h'.2.1, h h'.2.2⟩, h'.2⟩⟩)
    rfl rfl

/-- Induced subgraphs of ordered graphs with the same order have the same order. -/
theorem sameOrder_sub (h : D.SameOrder D') (hW : W ⊆ D.verts) :
    (D.sub W hW).SameOrder (D'.sub W (h.verts_eq ▸ hW)) where
  graph_eq := by
    ext u v; simp only [sub_adj, h.graph_eq]
  verts_eq := rfl
  rank_lt_iff u hu v hv := h.rank_lt_iff u (hW hu) v (hW hv)

/-- Two orders of the same induced subgraph that compare the vertices in the same way. -/
theorem sameOrder_induce {G : SimpleGraph V} {r r' : V → ℤ} {hr : Set.InjOn r W}
    {hr' : Set.InjOn r' W} (h : ∀ u ∈ W, ∀ v ∈ W, r u < r v ↔ r' u < r' v) :
    (OGraph.induce G W r hr).SameOrder (OGraph.induce G W r' hr') := ⟨rfl, rfl, h⟩

/-- An arm of an induced ordered subgraph is an arm. -/
theorem _root_.Eppdc.IsArm.of_sub {hW : W ⊆ D.verts} (h : IsArm (D.sub W hW) s w) : IsArm D s w :=
  ⟨h.1, h.isChain.imp fun _ _ h => h.1, h.nodup, h.sign⟩

/-- A chain word with all letters in `W` is a chain word of the subgraph induced on `W`. -/
theorem isChain_sub {hW : W ⊆ D.verts} (h : w.IsChain D.graph.Adj) (hw : ∀ u ∈ w, u ∈ W) :
    w.IsChain (D.sub W hW).graph.Adj := by
  induction w with
  | nil => exact List.isChain_nil
  | cons a l ih =>
    cases l with
    | nil => exact List.isChain_singleton _
    | cons b l =>
      obtain ⟨h1, h2⟩ := List.isChain_cons_cons.1 h
      exact List.isChain_cons_cons.2 ⟨⟨h1, hw a (by simp), hw b (by simp)⟩,
        ih h2 fun u hu => hw u (List.mem_cons_of_mem _ hu)⟩

/-- The arms of an induced ordered subgraph are the arms with all vertices in the set. -/
theorem isArm_sub_iff {hW : W ⊆ D.verts} (hs : s.1 ∈ W) :
    IsArm (D.sub W hW) s w ↔ IsArm D s w ∧ ∀ u ∈ w, u ∈ W :=
  ⟨fun h => ⟨h.of_sub, h.mem_verts hs⟩,
    fun h => ⟨h.1.1, isChain_sub h.1.isChain h.2, h.1.nodup, h.1.sign⟩⟩

/-- Between two different vertices of an ordered graph one is smaller. -/
theorem rank_ne (ha : a ∈ D.verts) (hb : b ∈ D.verts) (h : a ≠ b) : D.rank a ≠ D.rank b :=
  fun e => h (D.rank_injOn ha hb e)

/-! ### Counting starts -/

/-- An ordered graph has finitely many starts. -/
instance finite_port (D : OGraph V) : Finite D.Port :=
  Finite.of_injective (fun s : D.Port => (⟨s.1, OGraph.mem_starts.2 s.2⟩ : D.starts))
    fun _ _ h => Subtype.ext (congrArg (fun x : D.starts => x.1) h)

instance nonempty_perfMatching (D : OGraph V) : Nonempty (PerfMatching D.Port) := ⟨D.flipMatching⟩

/-- Counting starts by means of ports. -/
theorem card_starts_filter (D : OGraph V) (p : Start V → Prop) [DecidablePred p] :
    (D.starts.filter p).card = Nat.card {s : D.Port // p s.1} := by
  rw [← Nat.card_eq_finsetCard]
  exact Nat.card_congr
    { toFun := fun s => ⟨⟨s.1, OGraph.mem_starts.1 (Finset.mem_filter.1 s.2).1⟩,
        (Finset.mem_filter.1 s.2).2⟩
      invFun := fun s => ⟨s.1.1, Finset.mem_filter.2 ⟨OGraph.mem_starts.2 s.1.2, s.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The number of elements with a property as a sum. -/
theorem natCard_subtype_eq_sum {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] :
    Nat.card {x // p x} = ∑ x, if p x then 1 else 0 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]

theorem natCard_subtype_eq_zero {α : Type*} {p : α → Prop} (h : ∀ x, ¬ p x) :
    Nat.card {x // p x} = 0 := by
  have : IsEmpty {x // p x} := ⟨fun x => h x.1 x.2⟩
  exact Nat.card_of_isEmpty

/-! ### Closing for families of terminal vertices -/

/-- The family with terminal vertices `t` closes the exterior matching `M`: the relation of
`SysCloses` for an arbitrary set of ports. -/
def FamCloses {S U : Type*} (t : S → U) (M : PerfMatching S) : Prop :=
  ∀ x y, Relation.ReflTransGen (fun a b => t a = t b ∨ b = M.mate a) x y

theorem sysCloses_iff_famCloses {σ : Start V → List V} {M : PerfMatching D.Port} :
    SysCloses D σ M ↔ FamCloses (fun s : D.Port => (σ s.1).getLast?) M := Iff.rfl

/-- `FamCloses` is invariant under a bijection of the ports. -/
theorem famCloses_map {S T U : Type*} (e : S ≃ T) {t : S → U} {t' : T → U}
    (h : ∀ s, t' (e s) = t s) (M : PerfMatching S) : FamCloses t' (M.map e) ↔ FamCloses t M := by
  constructor
  · intro H x y
    have := (H (e x) (e y)).lift e.symm (p := fun a b => t a = t b ∨ b = M.mate a) ?_
    · simpa [Function.onFun] using this
    · intro a b hab
      obtain ⟨a, rfl⟩ := e.surjective a
      obtain ⟨b, rfl⟩ := e.surjective b
      simpa [h, Function.onFun] using hab
  · intro H x y
    have := (H (e.symm x) (e.symm y)).lift e
      (p := fun a b => t' a = t' b ∨ b = (M.map e).mate a) ?_
    · simpa [Function.onFun] using this
    · intro a b hab
      simpa [h, Function.onFun] using hab

/-- A matching whose pairs have equal terminal vertices and that closes `M`. -/
theorem famCloses_of_closes {S U : Type*} {t : S → U} {A M : PerfMatching S}
    (hA : ∀ s, t (A.mate s) = t s) (h : A.Closes M) : FamCloses t M := fun x y =>
  Relation.ReflTransGen.mono (fun a b => by
    rintro (rfl | rfl)
    · exact Or.inl (hA a).symm
    · exact Or.inr rfl) x y (h x y)

section Systems

variable [DecidableEq V] {σ : Start V → List V}

/-- A system is a paired family. -/
theorem paired_of_isSystem (hσ : IsSystem D σ) : Paired fun s : D.Port => (σ s.1).getLast? :=
  hσ.existsUnique_mate

/-- The two definitions of the terminal matching agree. -/
theorem paired_matching_eq (hσ : IsSystem D σ) :
    (paired_of_isSystem hσ).matching = hσ.terminalMatching :=
  Paired.matching_eq _ hσ.getLast?_mate

end Systems

end Eppdc.Joining
