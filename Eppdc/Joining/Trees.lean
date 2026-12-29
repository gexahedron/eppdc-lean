module

public import Eppdc.Joining.Leaf
public import Eppdc.Matchings.Lists
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Small trees (Lemma `lem:trees`)

* `isFlexible_of_embedding`: flexibility is invariant under isomorphisms of ordered graphs.
* `isFlexible_of_two_rows`: two rows with nested lists that share a stop.
* `IsOrderedPath D m p`, `isFlexible_path`: Lemma `lem:trees` (i).
* `exists_flexible_order_small`, `exists_flexible_order_tree`: Lemma `lem:trees` (ii).
-/

@[expose] public section

namespace Eppdc.Joining

open SimpleGraph PerfMatching

universe u

/-! ### Isomorphic ordered graphs -/

section Embedding

variable {V V' : Type*} [DecidableEq V] [DecidableEq V'] {φ : V → V'}

omit [DecidableEq V] [DecidableEq V'] in
theorem usesEdge_map (hφ : Function.Injective φ) (w : List V) (u v : V) :
    UsesEdge (w.map φ) (φ u) (φ v) ↔ UsesEdge w u v := by
  induction w with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l =>
      simp only [List.map_cons, usesEdge_cons_cons, hφ.eq_iff] at ih ⊢
      rw [ih]

/-- The map of starts that belongs to a map of vertices. -/
def mapStart (φ : V → V') (s : Start V) : Start V' := (φ s.1, s.2)

omit [DecidableEq V] [DecidableEq V'] in
theorem mapStart_injective (hφ : Function.Injective φ) : Function.Injective (mapStart φ) :=
  fun _ _ h => Prod.ext (hφ (Prod.mk.inj h).1) (Prod.mk.inj h).2

/-- Flexibility is transported along an injective map that is an isomorphism of the ordered
graphs. -/
theorem isFlexible_of_embedding {D : OGraph V} {D' : OGraph V'} (hφ : Function.Injective φ)
    (hv : D'.verts = D.verts.image φ)
    (hadj : ∀ u ∈ D.verts, ∀ v ∈ D.verts, D'.graph.Adj (φ u) (φ v) ↔ D.graph.Adj u v)
    (hlt : ∀ u ∈ D.verts, ∀ v ∈ D.verts, D'.rank (φ u) < D'.rank (φ v) ↔ D.rank u < D.rank v)
    (h : IsFlexible D) : IsFlexible D' := by
  have hmem : ∀ v, φ v ∈ D'.verts ↔ v ∈ D.verts := fun v => by
    rw [hv, Finset.mem_image]
    exact ⟨fun ⟨x, hx, e⟩ => hφ e ▸ hx, fun h => ⟨v, h, rfl⟩⟩
  let e₀ : D.Port → D'.Port := fun s => ⟨mapStart φ s.1, (hmem _).2 s.2⟩
  have he₀ : Function.Bijective e₀ := by
    refine ⟨fun x y hxy => Subtype.ext (mapStart_injective hφ (congrArg Subtype.val hxy)), ?_⟩
    rintro ⟨⟨v, ε⟩, hx⟩
    have hx' : v ∈ D.verts.image φ := hv ▸ hx
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hx'
    exact ⟨⟨(u, ε), hu⟩, rfl⟩
  let e : D.Port ≃ D'.Port := Equiv.ofBijective e₀ he₀
  intro M
  obtain ⟨σ, hσ, hc⟩ := h (M.map e.symm)
  let τ : Start V' → List V' :=
    Function.extend (mapStart φ) (fun s => (σ s).map φ) fun _ => []
  have hτ : ∀ s, τ (mapStart φ s) = (σ s).map φ := fun s =>
    (mapStart_injective hφ).extend_apply _ _ s
  have hτ' : ∀ s : D.Port, τ (e s).1 = (σ s.1).map φ := fun s => hτ s.1
  refine ⟨τ, ⟨fun s hs => ?_, fun u v huv => ?_, fun v hv' => ?_⟩, ?_⟩
  · obtain ⟨s, rfl⟩ : ∃ x : D.Port, (e x).1 = s :=
      ⟨e.symm ⟨s, OGraph.mem_starts.1 hs⟩, by rw [Equiv.apply_symm_apply]⟩
    rw [hτ' s]
    have harm := hσ.arm s.1 (OGraph.mem_starts.2 s.2)
    have hw := harm.mem_verts s.2
    refine ⟨by rw [List.head?_map, harm.1]; rfl, ?_, harm.nodup.map hφ, ?_⟩
    · have key : ∀ w : List V, w.IsChain D.graph.Adj → (∀ u ∈ w, u ∈ D.verts) →
          (w.map φ).IsChain D'.graph.Adj := by
        intro w hc hw
        induction w with
        | nil => exact List.isChain_nil
        | cons a l ih =>
          cases l with
          | nil => exact List.isChain_singleton _
          | cons b l =>
            obtain ⟨h1, h2⟩ := List.isChain_cons_cons.1 hc
            exact List.isChain_cons_cons.2 ⟨(hadj a (hw a (by simp)) b (hw b (by simp))).2 h1,
              ih h2 fun u hu => hw u (List.mem_cons_of_mem _ hu)⟩
      exact key _ harm.isChain hw
    · intro u hu
      rw [← List.map_tail] at hu
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hu
      have h1 := harm.sign x hx
      have h2 := hw x (List.mem_of_mem_tail hx)
      obtain ⟨⟨v, _ | _⟩, hv⟩ := s
      · exact signOK_false.2 ((hlt x h2 v hv).2 (signOK_false.1 h1))
      · exact signOK_true.2 ((hlt v hv x h2).2 (signOK_true.1 h1))
  · obtain ⟨hu', hv''⟩ := D'.adj_mem huv
    rw [hv] at hu' hv''
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hu'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hv''
    rw [← hσ.edge_twice x y ((hadj x hx y hy).1 huv), card_starts_filter, card_starts_filter]
    refine (Nat.card_congr (e.subtypeEquiv fun s => ?_)).symm
    rw [hτ' s, usesEdge_map hφ]
  · rw [hv] at hv'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hv'
    rw [← hσ.term_twice x hx, card_starts_filter, card_starts_filter]
    refine (Nat.card_congr (e.subtypeEquiv fun s => ?_)).symm
    rw [hτ' s, List.getLast?_map]
    exact ⟨fun h => by rw [h]; rfl, fun h => Option.map_injective hφ h⟩
  · rw [sysCloses_iff_famCloses]
    refine (famCloses_map e.symm (t' := fun s : D.Port => ((σ s.1).getLast?).map φ)
      (fun s => ?_) M).1 fun x y => Relation.ReflTransGen.mono (fun a b hab => ?_) x y (hc x y)
    · obtain ⟨s, rfl⟩ := e.surjective s
      rw [Equiv.symm_apply_apply, hτ' s, List.getLast?_map]
    · exact hab.imp_left (congrArg (Option.map φ))

/-- A flexible order of a graph on a type of vertices, transported to an induced subgraph. -/
theorem exists_order_of_embedding {K : OGraph V} (hK : ∀ v, v ∈ K.verts) (hφ : Function.Injective φ)
    {G : SimpleGraph V'} {W : Finset V'} (hW : ∀ v, v ∈ W ↔ ∃ x, φ x = v)
    (hadj : ∀ x y, G.Adj (φ x) (φ y) ↔ K.graph.Adj x y) (h : IsFlexible K) :
    ∃ (r : V' → ℤ) (hr : Set.InjOn r W), (∀ x, r (φ x) = K.rank x) ∧
      IsFlexible (OGraph.induce G W r hr) := by
  let r : V' → ℤ := Function.extend φ K.rank 0
  have hr₀ : ∀ x, r (φ x) = K.rank x := fun x => hφ.extend_apply _ _ x
  have hr : Set.InjOn r W := by
    intro u hu v hv huv
    obtain ⟨x, rfl⟩ := (hW u).1 hu
    obtain ⟨y, rfl⟩ := (hW v).1 hv
    rw [hr₀, hr₀] at huv
    rw [K.rank_injOn (Finset.mem_coe.2 (hK x)) (Finset.mem_coe.2 (hK y)) huv]
  refine ⟨r, hr, hr₀, isFlexible_of_embedding hφ ?_ (fun x _ y _ => ?_) (fun x _ y _ => ?_) h⟩
  · ext v
    change v ∈ W ↔ _
    rw [hW, Finset.mem_image]
    exact ⟨fun ⟨x, hx⟩ => ⟨x, hK x, hx⟩, fun ⟨x, _, hx⟩ => ⟨x, hx⟩⟩
  · rw [← hadj x y]
    exact ⟨fun h => h.1, fun h => ⟨h, (hW _).2 ⟨x, rfl⟩, (hW _).2 ⟨y, rfl⟩⟩⟩
  · change r (φ x) < r (φ y) ↔ _
    rw [hr₀, hr₀]

end Embedding

/-! ### Two rows with nested lists -/

instance {V : Type*} (D : OGraph V) (s : Start V) (u : V) : Decidable (SignOK D s u) := by
  unfold SignOK; infer_instance

instance {V : Type*} [DecidableEq V] (D : OGraph V) [DecidableRel D.graph.Adj] (s : Start V)
    (w : List V) : Decidable (IsArm D s w) := by
  unfold IsArm; infer_instance

/-- Two rows with nested lists that share a stop, as a criterion for the flexibility of a small
ordered graph on `Fin n`.  The starts are numbered by `e`: first the sources of the two rows, then
the ports that are targets.  The word `σ f₁ f₂ s` belongs to the assignments `f₁`, `f₂`, and `lab`
gives the vertex of a target. -/
theorem isFlexible_of_two_rows {n s₁ s₂ p : ℕ} (D : OGraph (Fin n)) (hD : ∀ v, v ∈ D.verts)
    (cl : Fin s₁ ⊕ Fin s₂ ≃ Fin p ⊕ (Unit × Bool)) (e : (Fin s₁ ⊕ Fin s₂) ⊕ Fin p → Start (Fin n))
    (he : Function.Bijective e)
    (σ : (Fin s₁ → Fin s₁) → (Fin s₂ → Fin s₂) → Start (Fin n) → List (Fin n))
    (lab : Fin p ⊕ Unit → Fin n)
    (hstop : ∃ (b : Bool) (y₁ : Fin s₁) (y₂ : Fin s₂),
      cl (Sum.inl y₁) = Sum.inr ((), b) ∧ cl (Sum.inr y₂) = Sum.inr ((), !b))
    (hsys : ∀ (f₁ : Fin s₁ → Fin s₁) (f₂ : Fin s₂ → Fin s₂), Function.Injective f₁ →
      Function.Injective f₂ → (∀ i, (f₁ i : ℕ) ≤ i + 1) → (∀ i, (f₂ i : ℕ) ≤ i + 1) →
      IsSystem D (σ f₁ f₂))
    (hlast : ∀ (f₁ : Fin s₁ → Fin s₁) (f₂ : Fin s₂ → Fin s₂), Function.Injective f₁ →
      Function.Injective f₂ → (∀ i, (f₁ i : ℕ) ≤ i + 1) → (∀ i, (f₂ i : ℕ) ≤ i + 1) →
      (∀ x, (σ f₁ f₂ (e (Sum.inl x))).getLast? =
        some (lab (Sum.map id Prod.fst (cl (Sum.map f₁ f₂ x))))) ∧
      ∀ y, (σ f₁ f₂ (e (Sum.inr y))).getLast? = some (lab (Sum.inl y))) :
    IsFlexible D := by
  intro M
  let e' : (Fin s₁ ⊕ Fin s₂) ⊕ Fin p ≃ D.Port :=
    (Equiv.ofBijective e he).trans (Equiv.subtypeUnivEquiv fun s : Start (Fin n) => hD s.1).symm
  have he' : ∀ z, (e' z).1 = e z := fun _ => rfl
  obtain ⟨b, y₁, y₂, h1, h2⟩ := hstop
  obtain ⟨_, ⟨f₁, hf₁, f₂, hf₂, rfl⟩, hc⟩ := flexible_rows_nestedLists_two cl (Equiv.refl _)
    (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) ⟨(), b, y₁, y₂, h1, h2⟩ (M.map e'.symm)
  obtain ⟨h3, h4⟩ := hlast f₁ f₂ f₁.injective f₂.injective hf₁ hf₂
  refine ⟨σ f₁ f₂, hsys f₁ f₂ f₁.injective f₂.injective hf₁ hf₂, ?_⟩
  rw [sysCloses_iff_famCloses]
  refine (famCloses_map e'.symm (t' := fun z => (σ f₁ f₂ (e z)).getLast?) (fun s => ?_) M).1
    (famCloses_of_closes (fun z => ?_) hc)
  · rw [← he', Equiv.apply_symm_apply]
  · have key : ∀ z, (σ f₁ f₂ (e z)).getLast? =
        some (lab (portLabel cl (Equiv.sumCongr f₁ f₂) z)) := by
      rintro (x | y)
      · exact h3 x
      · exact h4 y
    change (σ f₁ f₂ (e _)).getLast? = _
    rw [key, key, portLabel_mate]

/-! ### The path and the star -/

/-- The path `012` in its natural order. -/
def pathThree : OGraph (Fin 3) where
  graph := { Adj := fun i j => i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
             symm := ⟨fun _ _ h => h.symm⟩
             loopless := ⟨fun i h => by omega⟩ }
  verts := Finset.univ
  rank := fun i => i.1
  rank_injOn := fun i _ j _ h => by
    simp only at h
    exact Fin.ext (by omega)
  adj_mem := fun _ _ _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩

instance : DecidableRel pathThree.graph.Adj := fun i j =>
  inferInstanceAs (Decidable (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1))

/-- The star with centre `1` and leaves `0`, `2`, `3`: the order `l, c, r, s` of the paper. -/
def starFour : OGraph (Fin 4) where
  graph := { Adj := fun i j => i ≠ j ∧ (i = 1 ∨ j = 1)
             symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
             loopless := ⟨fun i h => h.1 rfl⟩ }
  verts := Finset.univ
  rank := fun i => i.1
  rank_injOn := fun i _ j _ h => by
    simp only at h
    exact Fin.ext (by omega)
  adj_mem := fun _ _ _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩

instance : DecidableRel starFour.graph.Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j ∧ (i = 1 ∨ j = 1)))

/-- The targets of the two rows for `pathThree`: in each row the stop `1` and a leaf. -/
def clThree : Fin 2 ⊕ Fin 2 ≃ Fin 2 ⊕ (Unit × Bool) where
  toFun := Sum.elim ![Sum.inr ((), false), Sum.inl 0] ![Sum.inr ((), true), Sum.inl 1]
  invFun := Sum.elim ![Sum.inl 1, Sum.inr 1] fun b => if b.2 then Sum.inr 0 else Sum.inl 0
  left_inv := by decide
  right_inv := by decide

/-- The systems on `pathThree`: `0⁺, 1⁺` end at `1` or at `2`, and `2⁻, 1⁻` end at `1` or at `0`. -/
def sysThree (f₁ f₂ : Fin 2 → Fin 2) : Start (Fin 3) → List (Fin 3)
  | (0, true) => [0, 1] ++ if f₁ 0 = 1 then [2] else []
  | (1, true) => [1] ++ if f₁ 1 = 1 then [2] else []
  | (2, false) => [2, 1] ++ if f₂ 0 = 1 then [0] else []
  | (1, false) => [1] ++ if f₂ 1 = 1 then [0] else []
  | (i, _) => [i]

/-- The three conditions in `IsSystem`, as a decidable proposition. -/
def SystemCheck {n : ℕ} (D : OGraph (Fin n)) (σ : Start (Fin n) → List (Fin n)) : Prop :=
  (∀ s ∈ D.starts, IsArm D s (σ s)) ∧ (∀ u v, D.graph.Adj u v →
    (D.starts.filter fun s => UsesEdge (σ s) u v).card = 2) ∧
    ∀ v ∈ D.verts, (D.starts.filter fun s => (σ s).getLast? = some v).card = 2

instance {n : ℕ} (D : OGraph (Fin n)) [DecidableRel D.graph.Adj]
    (σ : Start (Fin n) → List (Fin n)) : Decidable (SystemCheck D σ) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

theorem SystemCheck.isSystem {n : ℕ} {D : OGraph (Fin n)} {σ : Start (Fin n) → List (Fin n)}
    (h : SystemCheck D σ) : IsSystem D σ := ⟨h.1, h.2.1, h.2.2⟩

set_option maxRecDepth 100000 in
/-- The path `012` is flexible in the order `0, 1, 2`. -/
theorem isFlexible_pathThree : IsFlexible pathThree := by
  refine isFlexible_of_two_rows pathThree (fun v => Finset.mem_univ v) clThree
    (Sum.elim (Sum.elim ![(0, true), (1, true)] ![(2, false), (1, false)])
      ![(2, true), (0, false)]) (by decide) sysThree (Sum.elim ![2, 0] fun _ => 1)
    ⟨false, 0, 0, rfl, rfl⟩ (fun f₁ f₂ h1 h2 h3 h4 => SystemCheck.isSystem ?_) (by decide)
  have key : ∀ f₁ f₂ : Fin 2 → Fin 2, Function.Injective f₁ → Function.Injective f₂ →
      SystemCheck pathThree (sysThree f₁ f₂) := by decide
  exact key f₁ f₂ h1 h2

/-- The targets of the two rows for `starFour`: `c, l` and `c, r, s`. -/
def clFour : Fin 2 ⊕ Fin 3 ≃ Fin 3 ⊕ (Unit × Bool) where
  toFun := Sum.elim ![Sum.inr ((), false), Sum.inl 0] ![Sum.inr ((), true), Sum.inl 1, Sum.inl 2]
  invFun := Sum.elim ![Sum.inl 1, Sum.inr 1, Sum.inr 2]
    fun b => if b.2 then Sum.inr 0 else Sum.inl 0
  left_inv := by decide
  right_inv := by decide

/-- The systems on `starFour`: the rows `(c⁻, r⁻) → (c, l)` and `(s⁻, l⁺, c⁺) → (c, r, s)`. -/
def sysFour (f₁ : Fin 2 → Fin 2) (f₂ : Fin 3 → Fin 3) : Start (Fin 4) → List (Fin 4)
  | (1, false) => [1] ++ ![[], [0]] (f₁ 0)
  | (2, false) => [2, 1] ++ ![[], [0]] (f₁ 1)
  | (3, false) => [3, 1] ++ ![[], [2], [3]] (f₂ 0)
  | (0, true) => [0, 1] ++ ![[], [2], [3]] (f₂ 1)
  | (1, true) => [1] ++ ![[], [2], [3]] (f₂ 2)
  | (i, _) => [i]

set_option maxRecDepth 100000 in
/-- The star with three leaves is flexible in the order `l, c, r, s`. -/
theorem isFlexible_starFour : IsFlexible starFour := by
  refine isFlexible_of_two_rows starFour (fun v => Finset.mem_univ v) clFour
    (Sum.elim (Sum.elim ![(1, false), (2, false)] ![(3, false), (0, true), (1, true)])
      ![(0, false), (2, true), (3, true)]) (by decide) sysFour (Sum.elim ![0, 2, 3] fun _ => 1)
    ⟨false, 0, 0, rfl, rfl⟩ (fun f₁ f₂ h1 h2 h3 h4 => SystemCheck.isSystem ?_) (by decide)
  revert f₁ f₂
  decide

/-! ### Paths in their natural order -/

/-- The ordered graph `D` is the path `p 0, p 1, …, p m` with this order of its vertices. -/
structure IsOrderedPath {V : Type u} (D : OGraph V) (m : ℕ) (p : ℕ → V) : Prop where
  mem_iff : ∀ v, v ∈ D.verts ↔ ∃ i ≤ m, p i = v
  lt : ∀ i j, i < j → j ≤ m → D.rank (p i) < D.rank (p j)
  adj_iff : ∀ i ≤ m, ∀ j ≤ m, D.graph.Adj (p i) (p j) ↔ i + 1 = j ∨ j + 1 = i

namespace IsOrderedPath

variable {V : Type u} {D : OGraph V} {m : ℕ} {p : ℕ → V}

theorem inj (h : IsOrderedPath D m p) {i j : ℕ} (hi : i ≤ m) (hj : j ≤ m) (e : p i = p j) :
    i = j := by
  rcases lt_trichotomy i j with h1 | h1 | h1
  · have := h.lt i j h1 hj; rw [e] at this; omega
  · exact h1
  · have := h.lt j i h1 hi; rw [e] at this; omega

theorem lt_iff (h : IsOrderedPath D m p) {i j : ℕ} (hi : i ≤ m) (hj : j ≤ m) :
    D.rank (p i) < D.rank (p j) ↔ i < j := by
  refine ⟨fun h1 => ?_, fun h1 => h.lt i j h1 hj⟩
  by_contra h2
  rcases Nat.lt_or_eq_of_le (not_lt.1 h2) with h3 | rfl
  · have := h.lt j i h3 hi; omega
  · omega

/-- The last vertex of a path is a leaf. -/
theorem isLeafAt (h : IsOrderedPath D (m + 1) p) : IsLeafAt D (p m) (p (m + 1)) := by
  intro v
  constructor
  · intro hv
    obtain ⟨j, hj, rfl⟩ := (h.mem_iff v).1 (D.adj_mem hv).2
    rcases (h.adj_iff _ le_rfl j hj).1 hv with h1 | h1
    · omega
    · rw [show j = m by omega]
  · rintro rfl
    exact (h.adj_iff _ le_rfl m (by omega)).2 (Or.inr rfl)

variable [DecidableEq V]

theorem delVert (h : IsOrderedPath D (m + 1) p) :
    IsOrderedPath (delVert D (p (m + 1))) m p where
  mem_iff v := by
    change v ∈ D.verts.erase _ ↔ _
    rw [Finset.mem_erase, h.mem_iff]
    constructor
    · rintro ⟨h1, i, hi, rfl⟩
      exact ⟨i, by
        rcases Nat.lt_or_eq_of_le hi with h2 | rfl
        · omega
        · exact absurd rfl h1, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨fun e => by have := h.inj (by omega) le_rfl e; omega, i, by omega, rfl⟩
  lt i j hij hj := h.lt i j hij (by omega)
  adj_iff i hi j hj := by
    rw [← h.adj_iff i (by omega) j (by omega)]
    have h1 : ∀ i ≤ m, p i ∈ D.verts.erase (p (m + 1)) := fun i hi =>
      Finset.mem_erase.2 ⟨fun e => by have := h.inj (by omega) le_rfl e; omega,
        (h.mem_iff _).2 ⟨i, by omega, rfl⟩⟩
    exact ⟨fun h2 => h2.1, fun h2 => ⟨h2, h1 i hi, h1 j hj⟩⟩

end IsOrderedPath

/-- **Lemma `lem:trees` (i) (Small trees).**  For `m ≥ 2` the path `01⋯m` is flexible in the order
`0, 1, …, m` of its vertices. -/
theorem isFlexible_path {V : Type u} [DecidableEq V] {D : OGraph V} {m : ℕ} {p : ℕ → V}
    (hm : 2 ≤ m) (h : IsOrderedPath D m p) : IsFlexible D := by
  induction m, hm using Nat.le_induction generalizing D with
  | base =>
    refine isFlexible_of_embedding (D := pathThree) (φ := fun i : Fin 3 => p i.1)
      (fun i j e => Fin.ext (h.inj (by omega) (by omega) e)) ?_ (fun i _ j _ => ?_)
      (fun i _ j _ => ?_) isFlexible_pathThree
    · ext v
      rw [h.mem_iff, Finset.mem_image]
      exact ⟨fun ⟨i, hi, e⟩ => ⟨⟨i, by omega⟩, Finset.mem_univ _, e⟩,
        fun ⟨i, _, e⟩ => ⟨i.1, by omega, e⟩⟩
    · exact h.adj_iff i.1 (by omega) j.1 (by omega)
    · rw [h.lt_iff (by omega) (by omega)]
      change _ ↔ (i.1 : ℤ) < (j.1 : ℤ)
      omega
  | succ m hm ih =>
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    refine isFlexible_insertLeaf_of_leaf (t := p (k + 1)) (r := p (k + 1 + 1)) (t' := p k)
      ⟨h.isLeafAt, h.lt _ _ (by omega) le_rfl, fun v hv h1 h2 => Or.inl ?_⟩ h.delVert.isLeafAt
      (h.lt _ _ (by omega) (by omega)) (ih h.delVert)
    obtain ⟨i, hi, rfl⟩ := (h.mem_iff v).1 hv
    refine h.lt i (k + 1) ?_ (by omega)
    have h3 : i ≠ k + 1 := fun e => h1 (by rw [e])
    have h4 : i ≠ k + 1 + 1 := fun e => h2 (by rw [e])
    omega

/-- The path `0123` in its natural order. -/
def pathFour : OGraph (Fin 4) where
  graph := { Adj := fun i j => i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
             symm := ⟨fun _ _ h => h.symm⟩
             loopless := ⟨fun i h => by omega⟩ }
  verts := Finset.univ
  rank := fun i => i.1
  rank_injOn := fun i _ j _ h => by
    simp only at h
    exact Fin.ext (by omega)
  adj_mem := fun _ _ _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩

instance : DecidableRel pathFour.graph.Adj := fun i j =>
  inferInstanceAs (Decidable (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1))

theorem isFlexible_pathFour : IsFlexible pathFour := by
  have hval : ∀ i, i ≤ 3 → ((Fin.ofNat 4 i : Fin 4) : ℕ) = i := fun i hi => by
    simp only [Fin.ofNat]; omega
  refine isFlexible_path (m := 3) (p := fun i => Fin.ofNat 4 i) (by omega) ⟨fun v => ?_, ?_, ?_⟩
  · exact iff_of_true (Finset.mem_univ v) ⟨v.1, by omega, Fin.ext (hval _ (by omega))⟩
  · intro i j hij hj
    change (((Fin.ofNat 4 i : Fin 4) : ℕ) : ℤ) < (((Fin.ofNat 4 j : Fin 4) : ℕ) : ℤ)
    rw [hval i (by omega), hval j hj]; omega
  · intro i hi j hj
    change ((Fin.ofNat 4 i : Fin 4) : ℕ) + 1 = ((Fin.ofNat 4 j : Fin 4) : ℕ) ∨
      ((Fin.ofNat 4 j : Fin 4) : ℕ) + 1 = ((Fin.ofNat 4 i : Fin 4) : ℕ) ↔ _
    rw [hval i hi, hval j hj]

/-! ### Trees with three or four vertices -/

/-- The vertex `x` has exactly one neighbour in `W`: it is a leaf of `G[W]`. -/
def IsLeafIn {V : Type u} (G : SimpleGraph V) (W : Finset V) (x : V) : Prop :=
  ∃ a ∈ W, ∀ v ∈ W, G.Adj x v ↔ v = a

/-- In a connected graph a set that contains a vertex and is closed under neighbours is
everything. -/
theorem forall_of_connected {V : Type u} {G : SimpleGraph V} {W : Finset V}
    (hG : (G.induce {v | v ∈ W}).Connected) (X : V → Prop) {x : V} (hx : x ∈ W) (hX : X x)
    (hcl : ∀ u ∈ W, X u → ∀ v ∈ W, G.Adj u v → X v) : ∀ v ∈ W, X v := by
  intro v hv
  obtain ⟨p⟩ := hG ⟨x, hx⟩ ⟨v, hv⟩
  by_contra hne
  obtain ⟨d, -, h1, h2⟩ := p.exists_boundary_dart {z | X z.1} hX hne
  exact h2 (hcl d.fst.1 d.fst.2 h1 d.snd.1 d.snd.2 d.adj)

theorem injective_three {V : Type u} {a b c : V} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c) :
    Function.Injective (![a, b, c] : Fin 3 → V) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [h1, h2, h3, h1.symm, h2.symm, h3.symm]

theorem injective_four {V : Type u} {a b c d : V} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : a ≠ d)
    (h4 : b ≠ c) (h5 : b ≠ d) (h6 : c ≠ d) : Function.Injective (![a, b, c, d] : Fin 4 → V) := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [h1, h2, h3, h4, h5, h6, h1.symm, h2.symm, h3.symm, h4.symm, h5.symm, h6.symm]

/-- Two graphs on `Fin n` agree if they agree on the pairs `i < j`. -/
theorem adj_iff_of_lt {V : Type u} {n : ℕ} {G : SimpleGraph V} {K : SimpleGraph (Fin n)}
    {φ : Fin n → V} (h : ∀ i j, i < j → (G.Adj (φ i) (φ j) ↔ K.Adj i j)) (i j : Fin n) :
    G.Adj (φ i) (φ j) ↔ K.Adj i j := by
  rcases lt_trichotomy i j with h1 | rfl | h1
  · exact h i j h1
  · exact iff_of_false (fun h => h.ne rfl) fun h => h.ne rfl
  · rw [G.adj_comm, K.adj_comm]; exact h j i h1

/-- **Lemma `lem:trees` (ii), for connected graphs.**  A connected graph with three or four vertices
and two different leaves `l` and `s` has a flexible order with smallest vertex `l` and greatest
vertex `s`.  (Such a graph is a tree.) -/
theorem exists_flexible_order_small {V : Type u} [DecidableEq V] {G : SimpleGraph V} {W : Finset V}
    (hG : (G.induce {v | v ∈ W}).Connected) (hW : W.card = 3 ∨ W.card = 4) {l s : V} (hl : l ∈ W)
    (hs : s ∈ W) (hls : l ≠ s) (hll : IsLeafIn G W l) (hsl : IsLeafIn G W s) :
    ∃ (r : V → ℤ) (hr : Set.InjOn r W), (∀ v ∈ W, r l ≤ r v) ∧ (∀ v ∈ W, r v ≤ r s) ∧
      IsFlexible (OGraph.induce G W r hr) := by
  obtain ⟨a, haW, ha⟩ := hll
  obtain ⟨b, hbW, hb⟩ := hsl
  have hla : G.Adj l a := (ha a haW).2 rfl
  have hsb : G.Adj s b := (hb b hbW).2 rfl
  have hal : a ≠ l := hla.ne'
  have hbs : b ≠ s := hsb.ne'
  -- the two leaves are not adjacent
  have hnls : ¬ G.Adj l s := by
    intro h
    have e1 := (ha s hs).1 h
    have e2 := (hb l hl).1 h.symm
    have h1 := forall_of_connected hG (fun v => v = l ∨ v = s) hl (Or.inl rfl) (by
      rintro u hu (rfl | rfl) v hv huv
      · exact Or.inr (((ha v hv).1 huv).trans e1.symm)
      · exact Or.inl (((hb v hv).1 huv).trans e2.symm))
    have h2 : W ⊆ {l, s} := fun v hv => by simpa using h1 v hv
    have := (Finset.card_le_card h2).trans Finset.card_le_two
    omega
  have has : a ≠ s := fun e => hnls (e ▸ hla)
  have hbl : b ≠ l := fun e => hnls (e ▸ hsb).symm
  have h3 : ({l, a, s} : Finset V).card = 3 := by
    rw [Finset.card_eq_three]
    exact ⟨l, a, s, hal.symm, hls, has, rfl⟩
  have hsub : ({l, a, s} : Finset V) ⊆ W := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> assumption
  have bound : ∀ {n : ℕ} {K : OGraph (Fin (n + 1))} {φ : Fin (n + 1) → V} {r : V → ℤ},
      (∀ v, v ∈ W ↔ ∃ x, φ x = v) → φ 0 = l → φ (Fin.last n) = s → (∀ x, K.rank x = (x.1 : ℤ)) →
      (∀ x, r (φ x) = K.rank x) → (∀ v ∈ W, r l ≤ r v) ∧ (∀ v ∈ W, r v ≤ r s) := by
    intro n K φ r h1 h2 h3 h4 h5
    constructor
    · intro v hv
      obtain ⟨x, rfl⟩ := (h1 v).1 hv
      rw [← h2, h5, h5, h4, h4]; simp
    · intro v hv
      obtain ⟨x, rfl⟩ := (h1 v).1 hv
      rw [← h3, h5, h5, h4, h4]
      have := x.2
      simp only [Fin.val_last]; omega
  rcases hW with hW | hW
  · -- three vertices
    have hWe : {l, a, s} = W := Finset.eq_of_subset_of_card_le hsub (by omega)
    have hba : b = a := by
      have := hbW
      rw [← hWe] at this
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      tauto
    subst hba
    have hmem : ∀ v, v ∈ W ↔ ∃ x, (![l, b, s] : Fin 3 → V) x = v := by
      intro v
      rw [← hWe]
      simp [Fin.exists_fin_succ, eq_comm]
    obtain ⟨r, hr, hr', hf⟩ := exists_order_of_embedding (K := pathThree) (φ := ![l, b, s])
      (fun v => Finset.mem_univ v) (injective_three hbl.symm hls hbs) hmem (G := G)
      (adj_iff_of_lt fun i j hij => by
        have hbs' : G.Adj b s := hsb.symm
        fin_cases i <;> fin_cases j <;> first
          | exact absurd hij (by decide)
          | exact iff_of_true (by assumption) (by decide)
          | exact iff_of_false (by assumption) (by decide)) isFlexible_pathThree
    obtain ⟨h1, h2⟩ := bound (K := pathThree) hmem rfl rfl (fun _ => rfl) hr'
    exact ⟨r, hr, h1, h2, hf⟩
  · -- four vertices
    obtain ⟨c, hcW, hc⟩ : ∃ c ∈ W, c ∉ ({l, a, s} : Finset V) :=
      Finset.exists_mem_notMem_of_card_lt_card (by omega)
    have hc' : c ≠ l ∧ c ≠ a ∧ c ≠ s := by simpa using hc
    obtain ⟨hcl, hca, hcs⟩ := hc'
    have h4 : (insert c ({l, a, s} : Finset V)).card = 4 := by
      rw [Finset.card_insert_of_notMem hc, h3]
    have hWe : insert c ({l, a, s} : Finset V) = W :=
      Finset.eq_of_subset_of_card_le (Finset.insert_subset hcW hsub) (by omega)
    have hW' : ∀ v, v ∈ W ↔ v = c ∨ v = l ∨ v = a ∨ v = s := fun v => by rw [← hWe]; simp
    have hlc : ¬ G.Adj l c := fun h => hca ((ha c hcW).1 h)
    have hac : G.Adj a c := by
      by_contra hac
      have h1 := forall_of_connected hG (fun v => v ≠ c) hl hcl.symm (by
        rintro u hu huc v hv huv rfl
        rcases (hW' u).1 hu with rfl | rfl | rfl | rfl
        · exact huc rfl
        · exact hlc huv
        · exact hac huv
        · -- then `s` is adjacent to `c`, and `c` has no other neighbour
          have e : v = b := (hb v hv).1 huv
          have h2 := forall_of_connected hG (fun x => x = u ∨ x = v) hu (Or.inl rfl) (by
            rintro x hx (rfl | rfl) y hy hxy
            · exact Or.inr (((hb y hy).1 hxy).trans e.symm)
            · rcases (hW' y).1 hy with rfl | rfl | rfl | rfl
              · exact Or.inr rfl
              · exact absurd hxy.symm hlc
              · exact absurd hxy.symm hac
              · exact Or.inl rfl) l hl
          rcases h2 with h2 | h2
          · exact hls h2
          · exact hcl h2.symm)
      exact h1 c hcW rfl
    have hbac : b = a ∨ b = c := by
      rcases (hW' b).1 hbW with h | h | h | h
      · exact Or.inr h
      · exact absurd h hbl
      · exact Or.inl h
      · exact absurd h hbs
    have hla' := hla.symm
    have hac' := hac.symm
    have hsb' := hsb.symm
    have hnls' : ¬ G.Adj s l := fun h => hnls h.symm
    have hlc' : ¬ G.Adj c l := fun h => hlc h.symm
    rcases hbac with rfl | rfl
    · -- the star
      have hsc : ¬ G.Adj s c := fun h => hca ((hb c hcW).1 h)
      have hsc' : ¬ G.Adj c s := fun h => hsc h.symm
      have hmem : ∀ v, v ∈ W ↔ ∃ x, (![l, b, c, s] : Fin 4 → V) x = v := by
        intro v
        rw [hW']
        simp only [Fin.exists_fin_succ, eq_comm (b := v)]
        simp
        tauto
      obtain ⟨r, hr, hr', hf⟩ := exists_order_of_embedding (K := starFour) (φ := ![l, b, c, s])
        (fun v => Finset.mem_univ v) (injective_four hbl.symm hcl.symm hls hca.symm hbs hcs) hmem (G := G)
        (adj_iff_of_lt fun i j hij => by
          fin_cases i <;> fin_cases j <;> first
            | exact absurd hij (by decide)
            | exact iff_of_true (by assumption) (by decide)
            | exact iff_of_false (by assumption) (by decide)) isFlexible_starFour
      obtain ⟨h1, h2⟩ := bound (K := starFour) hmem rfl rfl (fun _ => rfl) hr'
      exact ⟨r, hr, h1, h2, hf⟩
    · -- the path
      have hsa : ¬ G.Adj s a := fun h => hca ((hb a haW).1 h).symm
      have hsa' : ¬ G.Adj a s := fun h => hsa h.symm
      have hmem : ∀ v, v ∈ W ↔ ∃ x, (![l, a, b, s] : Fin 4 → V) x = v := by
        intro v
        rw [hW']
        simp only [Fin.exists_fin_succ, eq_comm (b := v)]
        simp
        tauto
      obtain ⟨r, hr, hr', hf⟩ := exists_order_of_embedding (K := pathFour) (φ := ![l, a, b, s])
        (fun v => Finset.mem_univ v) (injective_four hal.symm hbl.symm hls hca.symm has hbs) hmem (G := G)
        (adj_iff_of_lt fun i j hij => by
          fin_cases i <;> fin_cases j <;> first
            | exact absurd hij (by decide)
            | exact iff_of_true (by assumption) (by decide)
            | exact iff_of_false (by assumption) (by decide)) isFlexible_pathFour
      obtain ⟨h1, h2⟩ := bound (K := pathFour) hmem rfl rfl (fun _ => rfl) hr'
      exact ⟨r, hr, h1, h2, hf⟩

/-- **Lemma `lem:trees` (ii).**  Let `G[W]` be a tree with three or four vertices, and let `l` and
`s` be two different leaves of it.  Then `G[W]` has a flexible order with smallest vertex `l` and
greatest vertex `s`. -/
theorem exists_flexible_order_tree {V : Type u} [DecidableEq V] {G : SimpleGraph V} {W : Finset V}
    (hG : (G.induce {v | v ∈ W}).IsTree) (hW : W.card = 3 ∨ W.card = 4) {l s : V} (hl : l ∈ W)
    (hs : s ∈ W) (hls : l ≠ s) (hll : IsLeafIn G W l) (hsl : IsLeafIn G W s) :
    ∃ (r : V → ℤ) (hr : Set.InjOn r W), (∀ v ∈ W, r l ≤ r v) ∧ (∀ v ∈ W, r v ≤ r s) ∧
      IsFlexible (OGraph.induce G W r hr) :=
  exists_flexible_order_small hG.connected hW hl hs hls hll hsl

/-- Lemma `lem:trees` (ii) in terms of `HasFlexibleOrderFrom`. -/
theorem hasFlexibleOrderFrom_tree {V : Type u} [DecidableEq V] {G : SimpleGraph V} {W : Finset V}
    (hG : (G.induce {v | v ∈ W}).IsTree) (hW : W.card = 3 ∨ W.card = 4) {l s : V} (hl : l ∈ W)
    (hs : s ∈ W) (hls : l ≠ s) (hll : IsLeafIn G W l) (hsl : IsLeafIn G W s) :
    HasFlexibleOrderFrom G W l :=
  let ⟨r, hr, h1, _, h3⟩ := exists_flexible_order_tree hG hW hl hs hls hll hsl
  ⟨r, hr, h1, h3⟩

end Eppdc.Joining
