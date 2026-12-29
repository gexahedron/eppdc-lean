module

public import Eppdc.SubDefs
public import Eppdc.Systems.Terminal
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Logic.Function.Basic

/-!
# Transport of ordered graphs, systems and flexible orders

* `OGraph.Iso D D'`: an isomorphism of ordered graphs whose ambient types may differ: two maps
  that are inverse to each other on the vertex sets and preserve adjacency and order.
* `Iso.push σ`: the transported family of words.
* Invariance of `IsRelaxedSystem`, `IsSystem`, `SysCloses`, `FlexibleSet`, `RelaxedFlexibleSet`,
  `IsFlexible` and `FlexibleUpTo`.
* `OGraph.map f D`: the image of `D` under an embedding of the vertex types, and
  `OGraph.mapIso`.
* `connected_comap_iff`, `eligible_comap_iff`, `hasFlexibleOrderFrom_comap_iff`: the passage from
  the subgraph of `G` induced on `W` to a graph on `Fin n`, along an embedding `f : Fin n ↪ V`
  with image `W`; `exists_embedding` provides `f`.
-/

@[expose] public section

namespace Eppdc.Compute

open Eppdc SimpleGraph

universe u v

variable {V : Type u} {V' : Type v}

/-- The order of `D` is flexible up to the pair `{p, q}` (Definition `branch:upto`): every perfect
matching of the starts that does not contain this pair is closed by a system. -/
def FlexibleUpTo [DecidableEq V] (D : OGraph V) (p q : D.Port) : Prop :=
  ∀ M : PerfMatching D.Port, M.mate p ≠ q → ∃ σ, IsSystem D σ ∧ SysCloses D σ M

/-- Flexibility up to a pair is symmetric in the two starts. -/
theorem flexibleUpTo_comm [DecidableEq V] {D : OGraph V} {p q : D.Port} :
    FlexibleUpTo D p q ↔ FlexibleUpTo D q p := by
  have key : ∀ p q : D.Port, FlexibleUpTo D p q → FlexibleUpTo D q p := fun p q h M hM =>
    h M fun e => hM (by rw [← e, M.mate_mate])
  exact ⟨key p q, key q p⟩

/-- A system is a relaxed system without free starts. -/
theorem isRelaxedSystem_empty [DecidableEq V] {D : OGraph V} {σ : Start V → List V} :
    IsRelaxedSystem D ∅ σ ↔ IsSystem D σ :=
  ⟨fun h => ⟨fun s hs => h.arm s hs (Set.notMem_empty s), h.edge_twice, h.term_twice⟩,
    fun h => ⟨fun s hs _ => h.arm s hs, fun s _ hs => absurd hs (Set.notMem_empty s),
      h.edge_twice, h.term_twice⟩⟩

/-- An isomorphism of ordered graphs with possibly different ambient types. -/
structure OGraph.Iso (D : OGraph V) (D' : OGraph V') where
  /-- the map on the vertices -/
  fwd : V → V'
  /-- the inverse map -/
  inv : V' → V
  to_mem : ∀ v ∈ D.verts, fwd v ∈ D'.verts
  inv_mem : ∀ v ∈ D'.verts, inv v ∈ D.verts
  inv_to : ∀ v ∈ D.verts, inv (fwd v) = v
  to_inv : ∀ v ∈ D'.verts, fwd (inv v) = v
  adj_to : ∀ u v, D.graph.Adj u v → D'.graph.Adj (fwd u) (fwd v)
  adj_inv : ∀ u v, D'.graph.Adj u v → D.graph.Adj (inv u) (inv v)
  lt_iff : ∀ u ∈ D.verts, ∀ v ∈ D.verts, D.rank u < D.rank v ↔ D'.rank (fwd u) < D'.rank (fwd v)

namespace OGraph.Iso

variable {D : OGraph V} {D' : OGraph V'}

/-- The inverse isomorphism. -/
def symm (e : Iso D D') : Iso D' D where
  fwd := e.inv
  inv := e.fwd
  to_mem := e.inv_mem
  inv_mem := e.to_mem
  inv_to := e.to_inv
  to_inv := e.inv_to
  adj_to := e.adj_inv
  adj_inv := e.adj_to
  lt_iff := fun u hu v hv => by
    rw [e.lt_iff _ (e.inv_mem u hu) _ (e.inv_mem v hv), e.to_inv u hu, e.to_inv v hv]

/-- The map on the starts. -/
def start (e : Iso D D') (s : Start V) : Start V' := (e.fwd s.1, s.2)

/-- The bijection of the ports. -/
def port (e : Iso D D') : D.Port ≃ D'.Port where
  toFun s := ⟨e.start s.1, e.to_mem _ s.2⟩
  invFun s := ⟨e.symm.start s.1, e.inv_mem _ s.2⟩
  left_inv s := Subtype.ext (Prod.ext (e.inv_to _ s.2) rfl)
  right_inv s := Subtype.ext (Prod.ext (e.to_inv _ s.2) rfl)

/-- The transported family of words. -/
def push (e : Iso D D') (σ : Start V → List V) (s : Start V') : List V' :=
  (σ (e.symm.start s)).map e.fwd

theorem to_injOn (e : Iso D D') {u v : V} (hu : u ∈ D.verts) (hv : v ∈ D.verts)
    (h : e.fwd u = e.fwd v) : u = v := by
  rw [← e.inv_to u hu, h, e.inv_to v hv]

theorem isPathFrom_map (e : Iso D D') {v : V} (hv : v ∈ D.verts) {w : List V}
    (h : IsPathFrom D v w) : IsPathFrom D' (e.fwd v) (w.map e.fwd) := by
  have hmem : ∀ u ∈ w, u ∈ D.verts := mem_verts_of_isChain h.2.1 fun u hu => by
    rw [h.1] at hu; exact Option.some.inj hu ▸ hv
  refine ⟨by rw [List.head?_map, h.1]; rfl, ?_, ?_⟩
  · rw [List.isChain_map]
    exact h.2.1.imp fun a b hab => e.adj_to a b hab
  · exact List.Nodup.map_on (fun a ha b hb hab => e.to_injOn (hmem a ha) (hmem b hb) hab) h.2.2

theorem isArm_map (e : Iso D D') {s : Start V} (hs : s.1 ∈ D.verts) {w : List V}
    (h : IsArm D s w) : IsArm D' (e.start s) (w.map e.fwd) := by
  obtain ⟨h1, h2, h3⟩ := e.isPathFrom_map hs ⟨h.1, h.isChain, h.nodup⟩
  refine ⟨h1, h2, h3, fun u hu => ?_⟩
  rw [← List.map_tail] at hu
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hu
  have ha' := h.mem_verts hs a (List.mem_of_mem_tail ha)
  have h5 := h.sign a ha
  obtain ⟨x, _ | _⟩ := s
  · rw [signOK_false] at h5
    exact signOK_false.2 ((e.lt_iff _ ha' _ hs).1 h5)
  · rw [signOK_true] at h5
    exact signOK_true.2 ((e.lt_iff _ hs _ ha').1 h5)

theorem usesEdge_map (e : Iso D D') {w : List V} (hw : ∀ u ∈ w, u ∈ D.verts) {u v : V'}
    (hu : u ∈ D'.verts) (hv : v ∈ D'.verts) :
    UsesEdge (w.map e.fwd) u v ↔ UsesEdge w (e.inv u) (e.inv v) := by
  have key : ∀ u v : V', u ∈ D'.verts → v ∈ D'.verts →
      ((u, v) ∈ (w.map e.fwd).zip (w.map e.fwd).tail ↔ (e.inv u, e.inv v) ∈ w.zip w.tail) := by
    intro u v hu hv
    rw [← List.map_tail, List.zip_map, List.mem_map]
    constructor
    · rintro ⟨⟨a, b⟩, hab, h⟩
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      have := List.of_mem_zip hab
      rw [← h1, ← h2, e.inv_to a (hw a this.1), e.inv_to b (hw b (List.mem_of_mem_tail this.2))]
      exact hab
    · intro h
      exact ⟨_, h, Prod.ext (e.to_inv u hu) (e.to_inv v hv)⟩
  unfold UsesEdge
  rw [key u v hu hv, key v u hv hu]

theorem card_starts (e : Iso D D') (p : Start V → Prop) (q : Start V' → Prop) [DecidablePred p]
    [DecidablePred q] (h : ∀ s : Start V', s.1 ∈ D'.verts → (q s ↔ p (e.symm.start s))) :
    (D'.starts.filter q).card = (D.starts.filter p).card := by
  refine Finset.card_bij (fun s _ => e.symm.start s) (fun s hs => ?_) (fun s hs t ht hst => ?_)
    (fun s hs => ⟨e.start s, ?_, ?_⟩)
  · rw [Finset.mem_filter, OGraph.mem_starts] at hs ⊢
    exact ⟨e.inv_mem _ hs.1, (h s hs.1).1 hs.2⟩
  · rw [Finset.mem_filter, OGraph.mem_starts] at hs ht
    exact congrArg Subtype.val (e.port.symm.injective
      (a₁ := ⟨s, hs.1⟩) (a₂ := ⟨t, ht.1⟩) (Subtype.ext hst))
  · rw [Finset.mem_filter, OGraph.mem_starts] at hs ⊢
    refine ⟨e.to_mem _ hs.1, (h _ (e.to_mem _ hs.1)).2 ?_⟩
    rw [show e.symm.start (e.start s) = s from Prod.ext (e.inv_to _ hs.1) rfl]
    exact hs.2
  · rw [Finset.mem_filter, OGraph.mem_starts] at hs
    exact Prod.ext (e.inv_to _ hs.1) rfl

section Systems

variable [DecidableEq V] [DecidableEq V']

theorem isRelaxedSystem_push (e : Iso D D') {free : Set (Start V)} {σ : Start V → List V}
    (h : IsRelaxedSystem D free σ) :
    IsRelaxedSystem D' {s | e.symm.start s ∈ free} (e.push σ) := by
  have hback : ∀ s : Start V', s.1 ∈ D'.verts → e.start (e.symm.start s) = s :=
    fun s hs => Prod.ext (e.to_inv _ hs) rfl
  have hpath : ∀ s ∈ D.starts, IsPathFrom D s.1 (σ s) := fun s hs => by
    by_cases hf : s ∈ free
    · exact h.path s hs hf
    · have := h.arm s hs hf
      exact ⟨this.1, this.isChain, this.nodup⟩
  have hmem : ∀ s ∈ D.starts, ∀ u ∈ σ s, u ∈ D.verts := fun s hs =>
    mem_verts_of_isChain (hpath s hs).2.1 fun u hu => by
      rw [(hpath s hs).1] at hu; exact Option.some.inj hu ▸ OGraph.mem_starts.1 hs
  have hstart : ∀ s : Start V', s.1 ∈ D'.verts → e.symm.start s ∈ D.starts := fun s hs =>
    OGraph.mem_starts.2 (e.inv_mem _ hs)
  refine ⟨fun s hs hf => ?_, fun s hs hf => ?_, fun u v huv => ?_, fun v hv => ?_⟩
  · have hs' := OGraph.mem_starts.1 hs
    have := e.isArm_map (e.inv_mem _ hs') (h.arm _ (hstart s hs') hf)
    rwa [hback s hs'] at this
  · have hs' := OGraph.mem_starts.1 hs
    have := e.isPathFrom_map (e.inv_mem _ hs') (h.path _ (hstart s hs') hf)
    rwa [e.to_inv _ hs'] at this
  · obtain ⟨hu, hv⟩ := D'.adj_mem huv
    rw [← h.edge_twice _ _ (e.adj_inv u v huv)]
    exact e.card_starts _ _ fun s hs => e.usesEdge_map (hmem _ (hstart s hs)) hu hv
  · rw [← h.term_twice _ (e.inv_mem v hv)]
    refine e.card_starts _ _ fun s hs => ?_
    unfold push
    rw [List.getLast?_map, Option.map_eq_some_iff]
    constructor
    · rintro ⟨a, ha, rfl⟩
      rw [ha, e.inv_to a (hmem _ (hstart s hs) a (List.mem_of_getLast? ha))]
    · intro ha
      exact ⟨_, ha, e.to_inv v hv⟩

/-- Systems are transported to systems. -/
theorem isSystem_push (e : Iso D D') {σ : Start V → List V} (h : IsSystem D σ) :
    IsSystem D' (e.push σ) :=
  isRelaxedSystem_empty.1 (e.isRelaxedSystem_push (isRelaxedSystem_empty.2 h))

end Systems

/-- Closing is preserved by the transport. -/
theorem sysCloses_push (e : Iso D D') {σ : Start V → List V} {M : PerfMatching D'.Port}
    (h : SysCloses D σ (M.map e.port.symm)) : SysCloses D' (e.push σ) M := by
  intro x y
  have := (h (e.port.symm x) (e.port.symm y)).lift e.port (p := fun a b : D'.Port =>
      (e.push σ a.1).getLast? = (e.push σ b.1).getLast? ∨ b = M.mate a) ?_
  · simpa [Function.onFun] using this
  · intro a b hab
    have hb : ∀ s : D.Port, e.symm.start (e.port s).1 = s.1 := fun s =>
      Prod.ext (e.inv_to _ s.2) rfl
    rcases hab with hab | hab
    · refine .inl ?_
      unfold push
      rw [hb, hb, List.getLast?_map, List.getLast?_map, hab]
    · refine .inr ?_
      rw [hab]
      simp

variable [DecidableEq V] [DecidableEq V']

/-- Flexible sets of relaxed systems are transported to flexible sets of relaxed systems. -/
theorem relaxedFlexibleSet_push (e : Iso D D') {free : Set (Start V)}
    {𝔖 : Set (Start V → List V)} (h : RelaxedFlexibleSet D free 𝔖) :
    RelaxedFlexibleSet D' {s | e.symm.start s ∈ free} (e.push '' 𝔖) := by
  refine ⟨?_, fun M => ?_⟩
  · rintro _ ⟨σ, hσ, rfl⟩
    exact e.isRelaxedSystem_push (h.1 σ hσ)
  · obtain ⟨σ, hσ, hc⟩ := h.2 (M.map e.port.symm)
    exact ⟨_, ⟨σ, hσ, rfl⟩, e.sysCloses_push hc⟩

/-- Flexible sets of systems are transported to flexible sets of systems. -/
theorem flexibleSet_push (e : Iso D D') {𝔖 : Set (Start V → List V)} (h : FlexibleSet D 𝔖) :
    FlexibleSet D' (e.push '' 𝔖) := by
  refine ⟨?_, fun M => ?_⟩
  · rintro _ ⟨σ, hσ, rfl⟩
    exact e.isSystem_push (h.1 σ hσ)
  · obtain ⟨σ, hσ, hc⟩ := h.2 (M.map e.port.symm)
    exact ⟨_, ⟨σ, hσ, rfl⟩, e.sysCloses_push hc⟩

theorem isFlexible_mp (e : Iso D D') (h : IsFlexible D) : IsFlexible D' :=
  (e.flexibleSet_push (isFlexible_iff_flexibleSet.1 h)).isFlexible

/-- Isomorphic ordered graphs are flexible at the same time. -/
theorem isFlexible_iff (e : Iso D D') : IsFlexible D ↔ IsFlexible D' :=
  ⟨e.isFlexible_mp, e.symm.isFlexible_mp⟩

theorem flexibleUpTo_mp (e : Iso D D') {p q : D.Port} (h : FlexibleUpTo D p q) :
    FlexibleUpTo D' (e.port p) (e.port q) := by
  intro M hM
  obtain ⟨σ, hσ, hc⟩ := h (M.map e.port.symm) (by
    intro h'
    apply hM
    rw [← h']
    simp)
  exact ⟨_, e.isSystem_push hσ, e.sysCloses_push hc⟩

/-- Isomorphic ordered graphs are flexible up to corresponding pairs at the same time. -/
theorem flexibleUpTo_iff (e : Iso D D') {p q : D.Port} :
    FlexibleUpTo D p q ↔ FlexibleUpTo D' (e.port p) (e.port q) := by
  refine ⟨e.flexibleUpTo_mp, fun h => ?_⟩
  have := e.symm.flexibleUpTo_mp h
  rwa [show e.symm.port (e.port p) = p from e.port.symm_apply_apply p,
    show e.symm.port (e.port q) = q from e.port.symm_apply_apply q] at this

end OGraph.Iso

/-! ### The image under an embedding -/

/-- The image of an ordered graph under an embedding of the vertex types. -/
noncomputable def OGraph.map [Nonempty V] (f : V ↪ V') (D : OGraph V) : OGraph V' where
  graph := D.graph.map f
  verts := D.verts.map f
  rank := fun v => D.rank (Function.invFun f v)
  rank_injOn := by
    intro a ha b hb h
    obtain ⟨a, ha', rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 ha)
    obtain ⟨b, hb', rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hb)
    simp only [Function.leftInverse_invFun f.injective _] at h
    exact congrArg f (D.rank_injOn ha' hb' h)
  adj_mem := by
    rintro _ _ ⟨-, a, b, hab, rfl, rfl⟩
    exact ⟨Finset.mem_map_of_mem _ (D.adj_mem hab).1, Finset.mem_map_of_mem _ (D.adj_mem hab).2⟩

/-- An ordered graph is isomorphic to its image. -/
noncomputable def OGraph.mapIso [Nonempty V] (f : V ↪ V') (D : OGraph V) :
    OGraph.Iso D (OGraph.map f D) where
  fwd := f
  inv := Function.invFun f
  to_mem := fun _ hv => Finset.mem_map_of_mem _ hv
  inv_mem := fun v hv => by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hv
    rwa [Function.leftInverse_invFun f.injective a]
  inv_to := fun v _ => Function.leftInverse_invFun f.injective v
  to_inv := fun v hv => by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hv
    rw [Function.leftInverse_invFun f.injective a]
  adj_to := fun u v h => (SimpleGraph.map_adj_apply (G := D.graph) (f := f)).2 h
  adj_inv := by
    rintro _ _ ⟨-, a, b, hab, rfl, rfl⟩
    rwa [Function.leftInverse_invFun f.injective a, Function.leftInverse_invFun f.injective b]
  lt_iff := fun u _ v _ => by
    change _ ↔ D.rank (Function.invFun f (f u)) < D.rank (Function.invFun f (f v))
    rw [Function.leftInverse_invFun f.injective u, Function.leftInverse_invFun f.injective v]

/-! ### Induced subgraphs and graphs on `Fin n` -/

/-- A set with `n + 1` elements is the image of an embedding of `Fin (n + 1)` that maps `0` to a
prescribed element. -/
theorem exists_embedding [DecidableEq V] {W : Finset V} {n : ℕ} (hW : W.card = n + 1) {x : V}
    (hx : x ∈ W) : ∃ f : Fin (n + 1) ↪ V, Finset.univ.map f = W ∧ f 0 = x := by
  let e : Fin (n + 1) ≃ W := (W.equivFinOfCardEq hW).symm
  let e' := (Equiv.swap 0 (e.symm ⟨x, hx⟩)).trans e
  refine ⟨e'.toEmbedding.trans (Function.Embedding.subtype _), ?_, ?_⟩
  · ext v
    simp only [Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact (e' i).2
    · intro hv
      exact ⟨e'.symm ⟨v, hv⟩, by simp⟩
  · simp [e']

section Comap

variable {n : ℕ} {f : Fin n ↪ V} {W : Finset V} {G : SimpleGraph V}

theorem mem_of_map_univ (hf : Finset.univ.map f = W) (i : Fin n) : f i ∈ W := by
  rw [← hf]; exact Finset.mem_map_of_mem _ (Finset.mem_univ i)

theorem exists_of_map_univ (hf : Finset.univ.map f = W) {v : V} (hv : v ∈ W) : ∃ i, f i = v := by
  rw [← hf] at hv
  obtain ⟨i, -, hi⟩ := Finset.mem_map.1 hv
  exact ⟨i, hi⟩

/-- The subgraph induced on a set `B` of vertices, all in the image of `f`. -/
theorem connected_induce_comap_iff (B : Set V) (hB : ∀ v ∈ B, ∃ i, f i = v) :
    ((G.comap f).induce {i | f i ∈ B}).Connected ↔ (G.induce B).Connected := by
  let g : {i // i ∈ {i | f i ∈ B}} → {v // v ∈ B} := fun i => ⟨f i.1, i.2⟩
  have hg : Function.Bijective g := by
    refine ⟨fun a b h => Subtype.ext (f.injective (congrArg Subtype.val h)), fun v => ?_⟩
    obtain ⟨i, hi⟩ := hB v.1 v.2
    exact ⟨⟨i, by change f i ∈ B; rw [hi]; exact v.2⟩, Subtype.ext hi⟩
  let e : (G.comap f).induce {i | f i ∈ B} ≃g G.induce B :=
    { toEquiv := Equiv.ofBijective g hg, map_rel_iff' := Iff.rfl }
  exact e.connected_iff

/-- Connectivity of the induced subgraph on `W` and of its model on `Fin n`. -/
theorem connected_comap_iff (hf : Finset.univ.map f = W) :
    (G.comap f).Connected ↔ (G.induce (W : Set V)).Connected := by
  rw [← connected_induce_comap_iff (f := f) (W : Set V) fun v hv =>
    exists_of_map_univ hf (Finset.mem_coe.1 hv)]
  have : {i | f i ∈ (W : Set V)} = Set.univ :=
    Set.eq_univ_of_forall fun i => Finset.mem_coe.2 (mem_of_map_univ hf i)
  rw [this]
  exact (induceUnivIso _).connected_iff.symm

/-- Eligible vertices of the induced subgraph on `W` and of its model on `Fin n`. -/
theorem eligible_comap_iff (hf : Finset.univ.map f = W) (i : Fin n) :
    Eligible (G.comap f) Finset.univ i ↔ Eligible G W (f i) := by
  unfold Eligible
  have h1 := connected_induce_comap_iff (G := G) (f := f) {v | v ∈ W ∧ v ≠ f i} fun v hv =>
    exists_of_map_univ hf hv.1
  have h2 : {j | f j ∈ {v | v ∈ W ∧ v ≠ f i}} = {v | v ∈ (Finset.univ : Finset (Fin n)) ∧ v ≠ i} := by
    ext j
    simp [mem_of_map_univ hf j]
  rw [h2] at h1
  rw [h1]
  refine and_congr (by simp [mem_of_map_univ hf i]) (and_congr Iff.rfl ?_)
  constructor
  · rintro ⟨j, -, hj, h⟩
    exact ⟨f j, mem_of_map_univ hf j, fun h => hj (f.injective h), h⟩
  · rintro ⟨y, hy, hne, h⟩
    obtain ⟨j, rfl⟩ := exists_of_map_univ hf hy
    exact ⟨j, Finset.mem_univ j, fun h => hne (congrArg f h), h⟩

/-- Flexible orders of the induced subgraph on `W` and of its model on `Fin n`. -/
theorem hasFlexibleOrderFrom_comap_iff [DecidableEq V] (hf : Finset.univ.map f = W) (i : Fin n) :
    HasFlexibleOrderFrom (G.comap f) Finset.univ i ↔ HasFlexibleOrderFrom G W (f i) := by
  have : Nonempty (Fin n) := ⟨i⟩
  have hl := Function.leftInverse_invFun f.injective
  have iso : ∀ (r : Fin n → ℤ) (hr : Set.InjOn r (Finset.univ : Finset (Fin n))) (r' : V → ℤ)
      (hr' : Set.InjOn r' W) (_ : ∀ j, r' (f j) = r j),
      Nonempty (OGraph.Iso (OGraph.induce (G.comap f) Finset.univ r hr) (OGraph.induce G W r' hr')) := by
    intro r hr r' hr' h
    refine ⟨⟨f, Function.invFun f, fun j _ => mem_of_map_univ hf j, fun _ _ => Finset.mem_univ _,
      fun j _ => hl j, fun v hv => ?_, fun a b hab => ?_, fun a b hab => ?_, fun a _ b _ => ?_⟩⟩
    · obtain ⟨j, rfl⟩ := exists_of_map_univ hf hv
      rw [hl j]
    · exact ⟨hab.1, mem_of_map_univ hf a, mem_of_map_univ hf b⟩
    · obtain ⟨h1, h2, h3⟩ := hab
      obtain ⟨a, rfl⟩ := exists_of_map_univ hf h2
      obtain ⟨b, rfl⟩ := exists_of_map_univ hf h3
      rw [hl a, hl b]
      exact ⟨h1, Finset.mem_univ _, Finset.mem_univ _⟩
    · change r a < r b ↔ r' (f a) < r' (f b)
      rw [h, h]
  constructor
  · rintro ⟨r, hr, hmin, hflex⟩
    have h : ∀ j, r (Function.invFun f (f j)) = r j := fun j => by rw [hl j]
    have hr' : Set.InjOn (fun v => r (Function.invFun f v)) W := by
      intro a ha b hb hab
      obtain ⟨a, rfl⟩ := exists_of_map_univ hf (Finset.mem_coe.1 ha)
      obtain ⟨b, rfl⟩ := exists_of_map_univ hf (Finset.mem_coe.1 hb)
      simp only [h] at hab
      exact congrArg f (hr (Finset.mem_coe.2 (Finset.mem_univ a))
        (Finset.mem_coe.2 (Finset.mem_univ b)) hab)
    refine ⟨_, hr', fun v hv => ?_, ?_⟩
    · obtain ⟨j, rfl⟩ := exists_of_map_univ hf hv
      rw [h, h]
      exact hmin j (Finset.mem_univ j)
    · obtain ⟨e⟩ := iso r hr _ hr' h
      exact e.isFlexible_mp hflex
  · rintro ⟨r, hr, hmin, hflex⟩
    have hr' : Set.InjOn (fun j => r (f j)) (Finset.univ : Finset (Fin n)) := fun a _ b _ hab =>
      f.injective (hr (Finset.mem_coe.2 (mem_of_map_univ hf a))
        (Finset.mem_coe.2 (mem_of_map_univ hf b)) hab)
    refine ⟨_, hr', fun j _ => hmin _ (mem_of_map_univ hf j), ?_⟩
    obtain ⟨e⟩ := iso _ hr' r hr fun _ => rfl
    exact e.symm.isFlexible_mp hflex

end Comap

end Eppdc.Compute
