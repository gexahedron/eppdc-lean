module

public import Eppdc.Systems.Words
public import Eppdc.Matchings.Basic

/-!
# Change of the rank function, reversal, spanning subgraphs

* `OGraph.SameOrder D D'`: the same graph, the same vertex set, and ranks that compare the
  vertices in the same way.  Arms, zigzags, systems, `SysCloses` and `IsFlexible` agree.
* `OGraph.withRank`: `D` with another rank function; `OGraph.sameOrder_withRank`.
* `OGraph.reverse`: the reverse of an ordered graph; `isFlexible_reverse`,
  `flexibleSet_reverse`.
* `OGraph.restrict D F hF`: the spanning subgraph `F ≤ D.graph` with the order of `D`.
-/

@[expose] public section

namespace Eppdc

open SimpleGraph

universe u

variable {V : Type u} {D D' : OGraph V} {s : Start V} {w : List V} {a b x v : V}

/-! ### Order invariance -/

/-- Two ordered graphs with the same graph, the same vertices and the same order; the values of
the ranks may differ. -/
structure OGraph.SameOrder (D D' : OGraph V) : Prop where
  graph_eq : D.graph = D'.graph
  verts_eq : D.verts = D'.verts
  rank_lt_iff : ∀ u ∈ D.verts, ∀ v ∈ D.verts, D.rank u < D.rank v ↔ D'.rank u < D'.rank v

namespace OGraph.SameOrder

theorem refl (D : OGraph V) : D.SameOrder D := ⟨rfl, rfl, fun _ _ _ _ => Iff.rfl⟩

theorem symm (h : D.SameOrder D') : D'.SameOrder D :=
  ⟨h.graph_eq.symm, h.verts_eq.symm, fun u hu v hv =>
    (h.rank_lt_iff u (h.verts_eq ▸ hu) v (h.verts_eq ▸ hv)).symm⟩

theorem trans {D'' : OGraph V} (h : D.SameOrder D') (h' : D'.SameOrder D'') :
    D.SameOrder D'' :=
  ⟨h.graph_eq.trans h'.graph_eq, h.verts_eq.trans h'.verts_eq, fun u hu v hv =>
    (h.rank_lt_iff u hu v hv).trans
      (h'.rank_lt_iff u (h.verts_eq ▸ hu) v (h.verts_eq ▸ hv))⟩

theorem starts_eq (h : D.SameOrder D') : D.starts = D'.starts := by
  rw [OGraph.starts, OGraph.starts, h.verts_eq]

theorem signOK_iff (h : D.SameOrder D') (hs : s.1 ∈ D.verts) (hx : x ∈ D.verts) :
    SignOK D s x ↔ SignOK D' s x := by
  obtain ⟨v, _ | _⟩ := s
  · simpa using h.rank_lt_iff x hx v hs
  · simpa using h.rank_lt_iff v hs x hx

theorem btw_iff (h : D.SameOrder D') (ha : a ∈ D.verts) (hb : b ∈ D.verts) (hx : x ∈ D.verts) :
    Btw D a b x ↔ Btw D' a b x := by
  unfold Btw
  rw [h.rank_lt_iff a ha x hx, h.rank_lt_iff x hx b hb, h.rank_lt_iff b hb x hx,
    h.rank_lt_iff x hx a ha]

theorem isArm_mp (h : D.SameOrder D') (hw : IsArm D s w) : IsArm D' s w := by
  refine ⟨hw.1, h.graph_eq ▸ hw.isChain, hw.nodup, fun u hu => ?_⟩
  have hs : s.1 ∈ D.verts := by
    have e := hw.eq_cons
    obtain ⟨b, l, hl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hu)
    have hc := hw.isChain
    rw [e, hl] at hc
    exact (D.adj_mem (List.isChain_cons_cons.1 hc).1).1
  exact (h.signOK_iff hs (hw.mem_verts hs u (List.mem_of_mem_tail hu))).1 (hw.sign u hu)

/-- Arms depend only on the graph and the order. -/
theorem isArm_iff (h : D.SameOrder D') : IsArm D s w ↔ IsArm D' s w :=
  ⟨h.isArm_mp, h.symm.isArm_mp⟩

/-- Zigzags depend only on the order. -/
theorem isZigzag_iff (h : D.SameOrder D') (hw : ∀ u ∈ w, u ∈ D.verts) :
    IsZigzag D w ↔ IsZigzag D' w := by
  induction w with
  | nil => simp
  | cons a l ih =>
    match l with
    | [] => simp
    | [_] => simp
    | b :: c :: l =>
      rw [isZigzag_cons_cons_cons, isZigzag_cons_cons_cons,
        ih fun u hu => hw u (List.mem_cons_of_mem _ hu),
        h.btw_iff (hw a (by simp)) (hw b (by simp)) (hw c (by simp))]

/-- The identification of the two sets of starts. -/
def portEquiv (h : D.SameOrder D') : D.Port ≃ D'.Port :=
  Equiv.subtypeEquivRight fun s => by rw [h.verts_eq]

@[simp] theorem portEquiv_val (h : D.SameOrder D') (s : D.Port) : (h.portEquiv s).1 = s.1 := rfl

@[simp] theorem portEquiv_symm_val (h : D.SameOrder D') (s : D'.Port) :
    (h.portEquiv.symm s).1 = s.1 := rfl

end OGraph.SameOrder

/-- `SysCloses` is invariant under a bijection of the ports that preserves the relation "same
terminal vertex". -/
theorem sysCloses_map {σ σ' : Start V → List V} (e : D.Port ≃ D'.Port)
    (h : ∀ s : D.Port, (σ' (e s).1).getLast? = (σ s.1).getLast?) (M : PerfMatching D.Port) :
    SysCloses D' σ' (M.map e) ↔ SysCloses D σ M := by
  constructor
  · intro H x y
    have := (H (e x) (e y)).lift e.symm (p := fun a b : D.Port =>
      (σ a.1).getLast? = (σ b.1).getLast? ∨ b = M.mate a) ?_
    · simpa [Function.onFun] using this
    · intro a b hab
      obtain ⟨a, rfl⟩ := e.surjective a
      obtain ⟨b, rfl⟩ := e.surjective b
      simpa [h, Function.onFun] using hab
  · intro H x y
    have := (H (e.symm x) (e.symm y)).lift e (p := fun a b : D'.Port =>
      (σ' a.1).getLast? = (σ' b.1).getLast? ∨ b = (M.map e).mate a) ?_
    · simpa [Function.onFun] using this
    · intro a b hab
      simpa [h, Function.onFun] using hab

namespace OGraph.SameOrder

theorem sysCloses_iff (h : D.SameOrder D') {σ : Start V → List V} (M : PerfMatching D.Port) :
    SysCloses D' σ (M.map h.portEquiv) ↔ SysCloses D σ M :=
  sysCloses_map h.portEquiv (fun _ => rfl) M

variable [DecidableEq V]

theorem isSystem_mp (h : D.SameOrder D') {σ : Start V → List V} (hσ : IsSystem D σ) :
    IsSystem D' σ where
  arm s hs := h.isArm_mp (hσ.arm s (h.starts_eq ▸ hs))
  edge_twice u v huv := by
    rw [← h.starts_eq]; exact hσ.edge_twice u v (h.graph_eq ▸ huv)
  term_twice v hv := by
    rw [← h.starts_eq]; exact hσ.term_twice v (h.verts_eq ▸ hv)

/-- Systems depend only on the graph and the order. -/
theorem isSystem_iff (h : D.SameOrder D') {σ : Start V → List V} :
    IsSystem D σ ↔ IsSystem D' σ := ⟨h.isSystem_mp, h.symm.isSystem_mp⟩

theorem flexibleSet_mp (h : D.SameOrder D') {𝔖 : Set (Start V → List V)}
    (h𝔖 : FlexibleSet D 𝔖) : FlexibleSet D' 𝔖 := by
  refine ⟨fun σ hσ => h.isSystem_mp (h𝔖.1 σ hσ), fun M => ?_⟩
  obtain ⟨σ, hσ, hc⟩ := h𝔖.2 (M.map h.portEquiv.symm)
  exact ⟨σ, hσ, by simpa using (h.sysCloses_iff _).2 hc⟩

/-- Flexibility of a set of systems depends only on the graph and the order. -/
theorem flexibleSet_iff (h : D.SameOrder D') {𝔖 : Set (Start V → List V)} :
    FlexibleSet D 𝔖 ↔ FlexibleSet D' 𝔖 := ⟨h.flexibleSet_mp, h.symm.flexibleSet_mp⟩

end OGraph.SameOrder

/-- The order of `D` is flexible iff the set of all systems is flexible. -/
theorem isFlexible_iff_flexibleSet [DecidableEq V] :
    IsFlexible D ↔ FlexibleSet D {σ | IsSystem D σ} :=
  ⟨fun h => ⟨fun _ h => h, h⟩, fun h => h.2⟩

/-- An ordered graph with a flexible set of systems has a flexible order. -/
theorem FlexibleSet.isFlexible [DecidableEq V] {𝔖 : Set (Start V → List V)}
    (h : FlexibleSet D 𝔖) : IsFlexible D := fun M =>
  let ⟨σ, hσ, hc⟩ := h.2 M; ⟨σ, h.1 σ hσ, hc⟩

/-- Flexibility depends only on the graph and the order. -/
theorem OGraph.SameOrder.isFlexible_iff [DecidableEq V] (h : D.SameOrder D') :
    IsFlexible D ↔ IsFlexible D' := by
  have : {σ | IsSystem D σ} = {σ | IsSystem D' σ} := Set.ext fun _ => h.isSystem_iff
  rw [isFlexible_iff_flexibleSet, isFlexible_iff_flexibleSet, h.flexibleSet_iff, this]

/-- `D` with another rank function. -/
def OGraph.withRank (D : OGraph V) (r : V → ℤ) (hr : Set.InjOn r D.verts) : OGraph V where
  graph := D.graph
  verts := D.verts
  rank := r
  rank_injOn := hr
  adj_mem := D.adj_mem

/-- Replacing the rank function by one that orders the vertices in the same way. -/
theorem OGraph.sameOrder_withRank (D : OGraph V) (r : V → ℤ) (hr : Set.InjOn r D.verts)
    (h : ∀ u ∈ D.verts, ∀ v ∈ D.verts, D.rank u < D.rank v ↔ r u < r v) :
    D.SameOrder (D.withRank r hr) := ⟨rfl, rfl, h⟩

/-! ### Reversal -/

/-- The start with the same origin and the opposite sign (the map `ϱ` of the paper). -/
def flipStart : Start V ≃ Start V where
  toFun s := (s.1, !s.2)
  invFun s := (s.1, !s.2)
  left_inv s := by simp
  right_inv s := by simp

@[simp] theorem flipStart_mk (v : V) (b : Bool) : flipStart (v, b) = (v, !b) := rfl

@[simp] theorem flipStart_fst (s : Start V) : (flipStart s).1 = s.1 := rfl

@[simp] theorem flipStart_snd (s : Start V) : (flipStart s).2 = !s.2 := rfl

@[simp] theorem flipStart_symm : (flipStart (V := V)).symm = flipStart := rfl

@[simp] theorem flipStart_flipStart (s : Start V) : flipStart (flipStart s) = s := by
  simp [flipStart]

/-- The reverse of an ordered graph: the same graph with the opposite order. -/
def OGraph.reverse (D : OGraph V) : OGraph V where
  graph := D.graph
  verts := D.verts
  rank := fun v => - D.rank v
  rank_injOn := fun _ hu _ hv h => D.rank_injOn hu hv (neg_injective h)
  adj_mem := D.adj_mem

@[simp] theorem OGraph.reverse_graph : D.reverse.graph = D.graph := rfl

@[simp] theorem OGraph.reverse_verts : D.reverse.verts = D.verts := rfl

@[simp] theorem OGraph.reverse_rank : D.reverse.rank v = - D.rank v := rfl

@[simp] theorem OGraph.reverse_starts : D.reverse.starts = D.starts := rfl

@[simp] theorem OGraph.reverse_reverse : D.reverse.reverse = D := by
  cases D; simp [OGraph.reverse]

theorem signOK_reverse : SignOK D.reverse (flipStart s) x ↔ SignOK D s x := by
  obtain ⟨v, _ | _⟩ := s <;> simp

/-- A path is an arm at `s` in `D` iff it is an arm at the opposite start in the reverse. -/
theorem isArm_reverse : IsArm D.reverse (flipStart s) w ↔ IsArm D s w := by
  simp only [IsArm, signOK_reverse, flipStart_fst, OGraph.reverse_graph]

/-- The same statement with the sign written out. -/
theorem isArm_reverse_iff {b : Bool} : IsArm D (v, b) w ↔ IsArm D.reverse (v, !b) w :=
  (isArm_reverse (s := (v, b))).symm

@[simp] theorem btw_reverse : Btw D.reverse a b x ↔ Btw D a b x := by
  simp only [Btw, OGraph.reverse_rank]; omega

/-- A path is a zigzag of `D` iff it is a zigzag of the reverse. -/
@[simp] theorem isZigzag_reverse : IsZigzag D.reverse w ↔ IsZigzag D w := by
  induction w with
  | nil => simp
  | cons a l ih =>
    match l with
    | [] => simp
    | [_] => simp
    | b :: c :: l => rw [isZigzag_cons_cons_cons, isZigzag_cons_cons_cons, ih, btw_reverse]

/-- The map `ϱ` on the starts of an ordered graph. -/
def OGraph.flipPort (D : OGraph V) : D.Port ≃ D.reverse.Port :=
  flipStart.subtypeEquiv fun _ => Iff.rfl

@[simp] theorem OGraph.flipPort_val (s : D.Port) : (D.flipPort s).1 = flipStart s.1 := rfl

/-- Closing is preserved by the reversal. -/
theorem sysCloses_reverse {σ : Start V → List V} (M : PerfMatching D.Port) :
    SysCloses D.reverse (σ ∘ flipStart) (M.map D.flipPort) ↔ SysCloses D σ M :=
  sysCloses_map D.flipPort (fun s => by simp) M

section Reverse

variable [DecidableEq V]

omit [DecidableEq V] in
/-- Counting starts is invariant under the change of all signs. -/
theorem card_filter_flipStart (D : OGraph V) (p : Start V → Prop) [DecidablePred p] :
    (D.starts.filter fun s => p (flipStart s)).card = (D.starts.filter p).card := by
  refine Finset.card_bij (fun s _ => flipStart s) (fun s hs => ?_)
    (fun _ _ _ _ h => flipStart.injective h) (fun s hs => ⟨flipStart s, ?_, by simp⟩)
  · simpa using hs
  · simpa using hs

theorem IsSystem.reverse {σ : Start V → List V} (hσ : IsSystem D σ) :
    IsSystem D.reverse (σ ∘ flipStart) where
  arm s hs := by
    have := isArm_reverse.2 (hσ.arm (flipStart s) (by simpa using hs))
    simpa using this
  edge_twice u v h :=
    (card_filter_flipStart D fun s => UsesEdge (σ s) u v).trans (hσ.edge_twice u v h)
  term_twice v h :=
    (card_filter_flipStart D fun s => (σ s).getLast? = some v).trans (hσ.term_twice v h)

/-- The systems on the reverse are the sign-flipped systems. -/
theorem isSystem_reverse {σ : Start V → List V} :
    IsSystem D.reverse (σ ∘ flipStart) ↔ IsSystem D σ := by
  refine ⟨fun h => ?_, IsSystem.reverse⟩
  have := h.reverse
  rw [OGraph.reverse_reverse] at this
  convert this using 1
  funext s; simp

theorem FlexibleSet.reverse {𝔖 : Set (Start V → List V)} (h : FlexibleSet D 𝔖) :
    FlexibleSet D.reverse ((· ∘ flipStart) '' 𝔖) := by
  refine ⟨?_, fun M => ?_⟩
  · rintro _ ⟨σ, hσ, rfl⟩
    exact (h.1 σ hσ).reverse
  · obtain ⟨σ, hσ, hc⟩ := h.2 (M.map D.flipPort.symm)
    exact ⟨_, ⟨σ, hσ, rfl⟩, by simpa using (sysCloses_reverse _).2 hc⟩

/-- Flexible sets of systems of the reverse. -/
theorem flexibleSet_reverse {𝔖 : Set (Start V → List V)} :
    FlexibleSet D.reverse ((· ∘ flipStart) '' 𝔖) ↔ FlexibleSet D 𝔖 := by
  refine ⟨fun h => ?_, FlexibleSet.reverse⟩
  have := h.reverse
  rw [OGraph.reverse_reverse, Set.image_image] at this
  convert this using 1
  have : (fun σ : Start V → List V => (σ ∘ flipStart) ∘ flipStart) = id := by
    funext σ s; simp
  rw [this, Set.image_id]

/-- The reverse of a flexible order is flexible. -/
theorem isFlexible_reverse : IsFlexible D.reverse ↔ IsFlexible D := by
  have key : ∀ D : OGraph V, IsFlexible D → IsFlexible D.reverse := fun D h =>
    (isFlexible_iff_flexibleSet.1 h).reverse.isFlexible
  exact ⟨fun h => by simpa using key _ h, key D⟩

end Reverse

/-! ### Spanning subgraphs -/

/-- The spanning subgraph `F` of an ordered graph, with the order of `D`. -/
def OGraph.restrict (D : OGraph V) (F : SimpleGraph V) (hF : F ≤ D.graph) : OGraph V where
  graph := F
  verts := D.verts
  rank := D.rank
  rank_injOn := D.rank_injOn
  adj_mem := fun _ _ h => D.adj_mem (hF h)

section Restrict

variable {F : SimpleGraph V} {hF : F ≤ D.graph}

@[simp] theorem OGraph.restrict_graph : (D.restrict F hF).graph = F := rfl

@[simp] theorem OGraph.restrict_verts : (D.restrict F hF).verts = D.verts := rfl

@[simp] theorem OGraph.restrict_rank : (D.restrict F hF).rank = D.rank := rfl

@[simp] theorem OGraph.restrict_starts : (D.restrict F hF).starts = D.starts := rfl

@[simp] theorem signOK_restrict : SignOK (D.restrict F hF) s x ↔ SignOK D s x := Iff.rfl

@[simp] theorem btw_restrict : Btw (D.restrict F hF) a b x ↔ Btw D a b x := Iff.rfl

@[simp] theorem isZigzag_restrict : IsZigzag (D.restrict F hF) w ↔ IsZigzag D w := by
  induction w with
  | nil => simp
  | cons a l ih =>
    match l with
    | [] => simp
    | [_] => simp
    | b :: c :: l => rw [isZigzag_cons_cons_cons, isZigzag_cons_cons_cons, ih, btw_restrict]

/-- An arm of the spanning subgraph is an arm of `D`. -/
theorem IsArm.of_restrict (h : IsArm (D.restrict F hF) s w) : IsArm D s w :=
  ⟨h.1, h.isChain.imp fun _ _ h => hF h, h.nodup, h.sign⟩

end Restrict

end Eppdc
