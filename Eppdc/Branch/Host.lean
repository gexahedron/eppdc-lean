module

public import Eppdc.Branch.Constructions

/-!
# Replacing a leaf by a unit

* `inward`, `outward`, `IsLeafCut`, `exists_leafCut`: Lemma `branch:leaf` (Starts at a leaf).
* `IsUnion`: a graph is the union of a graph on `B` and a graph on `v + D` that have only the
  vertex `v ∈ B` in common.
* `IsLeafExt`: the ordered graph `B_w` that arises from `B` by adding a leaf `w` at `v`, where the
  interval `D` replaces `w`.
* `IsHost`, `IsHost.exists_system`: the systems on `B ∪ (v + D)` that arise when the arrivals of a
  unit system on `v + D` are continued by paths of `B` and certain arms of `B` are continued by the
  paths at the departures.  This is the common part of `lem:bridge` and `lem:glue`.
-/

@[expose] public section

namespace Eppdc.Branch

open Eppdc SimpleGraph PerfMatching Joining

universe u

variable {V : Type u}

/-! ### Starts at a leaf -/

/-- The inward start `I_r` of the leaf `r` with the neighbour `t`. -/
def inward (K : OGraph V) (t r : V) : Start V := (r, decide (K.rank r < K.rank t))

/-- The outward start `O_r` of the leaf `r` with the neighbour `t`. -/
def outward (K : OGraph V) (t r : V) : Start V := (r, !decide (K.rank r < K.rank t))

/-- The statement of Lemma `branch:leaf` for the system `σ` on `K`: the arm at `O_r` is trivial, the
arm at `I_r` is `r y`, where `y` starts at the neighbour `t`, the arm at `q` is `x r`, where `x` ends
at `t`, and no other arm contains `r`. -/
structure IsLeafCut (K : OGraph V) (t r : V) (σ : Start V → List V) (q : Start V) (x y : List V) :
    Prop where
  out : σ (outward K t r) = [r]
  inn : σ (inward K t r) = r :: y
  head : y.head? = some t
  mem : q.1 ∈ K.verts
  ne : q.1 ≠ r
  eq : σ q = x ++ [r]
  last : x.getLast? = some t
  unique : ∀ s : Start V, s.1 ∈ K.verts → s.1 ≠ r → r ∈ σ s → s = q

variable [DecidableEq V] {K : OGraph V} {t r : V} {σ : Start V → List V}

/-- **Lemma `branch:leaf` (Starts at a leaf).**  See `IsLeafCut`. -/
theorem exists_leafCut (hσ : IsSystem K σ) (hl : IsLeafAt K t r) :
    ∃ q x y, IsLeafCut K t r σ q x y := by
  rcases lt_or_gt_of_ne (rank_ne hl.mem hl.mem_nbr hl.ne.symm) with h | h
  · obtain ⟨h1, ⟨l, h2⟩, s, hs, h3, ⟨l', h4⟩, h5⟩ := leaf_arms_reverse hσ hl h
    refine ⟨s, l' ++ [t], t :: l, ?_, ?_, rfl, by simpa using hs, h3, by simp [h4], by simp,
      fun s' h6 h7 h8 => h5 s' (by simpa using h6) h7 h8⟩
    · simp [outward, h, h1]
    · simp [inward, h, h2]
  · obtain ⟨h1, ⟨l, h2⟩, s, hs, h3, ⟨l', h4⟩, h5⟩ := leaf_arms hσ hl h
    have h' : ¬ K.rank r < K.rank t := not_lt.2 h.le
    refine ⟨s, l' ++ [t], t :: l, ?_, ?_, rfl, by simpa using hs, h3, by simp [h4], by simp,
      fun s' h6 h7 h8 => h5 s' (by simpa using h6) h7 h8⟩
    · simp [outward, h', h1]
    · simp [inward, h', h2]

namespace IsLeafCut

variable {q : Start V} {x y : List V} (H : IsLeafCut K t r σ q x y)
include H

/-- The start `q` is paired with `O_r` in the terminal matching. -/
theorem mate_eq (hσ : IsSystem K σ) (hr : r ∈ K.verts) :
    hσ.terminalMatching.mate ⟨q, H.mem⟩ = ⟨outward K t r, hr⟩ := by
  rw [hσ.mate_eq_iff]
  refine ⟨fun e => H.ne (congrArg (fun z : K.Port => z.1.1) e).symm, ?_⟩
  rw [H.out, H.eq]; simp

theorem sign_q (hσ : IsSystem K σ) : SignOK K q r := by
  have h := hσ.arm q (by simpa using H.mem)
  refine h.sign r ?_
  have h1 : r ∈ σ q := by rw [H.eq]; simp
  rw [h.eq_cons] at h1
  exact (List.mem_cons.1 h1).resolve_left H.ne.symm

/-- If the leaf is the greatest vertex, then `q` is a positive start. -/
theorem pos (hσ : IsSystem K σ) (hr : IsLast K r) : q.2 = true := by
  have h := H.sign_q hσ
  obtain ⟨q, _ | _⟩ := q
  · have := hr.2 q H.mem
    rw [signOK_false] at h; omega
  · rfl

/-- If the leaf is the smallest vertex, then `q` is a negative start. -/
theorem neg (hσ : IsSystem K σ) (hr : IsFirst K r) : q.2 = false := by
  have h := H.sign_q hσ
  obtain ⟨q, _ | _⟩ := q
  · rfl
  · have := hr.2 q H.mem
    rw [signOK_true] at h; omega

end IsLeafCut

/-! ### Unions with a common vertex -/

/-- The graph of `E` is the union of a graph on `B` and a graph on `v + D`, where `v ∈ B` is the
only common vertex. -/
structure IsUnion (E : OGraph V) (v : V) (B D : Finset V) : Prop where
  verts : ∀ x, x ∈ E.verts ↔ x ∈ B ∨ x ∈ D
  disj : ∀ x ∈ B, x ∉ D
  mem : v ∈ B
  adj : ∀ a ∈ B, ∀ d ∈ D, E.graph.Adj a d → a = v

theorem IsUnion.subset {E : OGraph V} {v : V} {B D : Finset V} (H : IsUnion E v B D) :
    insert v D ⊆ E.verts := fun x hx => (H.verts x).2 (by
  rcases Finset.mem_insert.1 hx with rfl | hx
  · exact Or.inl H.mem
  · exact Or.inr hx)

/-- The ordered graph `v, D` or `D, v` in a union. -/
abbrev IsUnion.part {E : OGraph V} {v : V} {B D : Finset V} (H : IsUnion E v B D) : OGraph V :=
  E.sub (insert v D) H.subset

/-- The arms on `B` that belong to a system on the union: `first s` is the part in `B` of the arm at
the start `s` of `B`, the arms at the `k` starts `own i` end at `v` and are continued in `D`, and the
paths `ent i` of `B`, which start at `v`, continue arms from `D`, whose sign is `ε`. -/
structure IsHost (E : OGraph V) (v : V) (B D : Finset V) (k : ℕ) (ε : Bool)
    (first : Start V → List V) (own : Fin k → Start V) (ent : Fin k → List V) : Prop where
  own_inj : Function.Injective own
  own_mem : ∀ i, (own i).1 ∈ B
  arm : ∀ s : Start V, s.1 ∈ B → IsArm E s (first s)
  arm_mem : ∀ s : Start V, s.1 ∈ B → ∀ x ∈ first s, x ∈ B
  own_last : ∀ i, (first (own i)).getLast? = some v
  ent_path : ∀ i, IsPathFrom E v (ent i)
  ent_mem : ∀ i, ∀ x ∈ ent i, x ∈ B
  own_sign : ∀ i, ∀ d ∈ D, SignOK E (own i) d
  ent_sign : ∀ s : Start V, s.1 ∈ D → s.2 = ε → ∀ i, ∀ y ∈ (ent i).tail, SignOK E s y
  edge : ∀ a ∈ B, ∀ b ∈ B, E.graph.Adj a b →
    ExTwo fun t : {s : Start V // s.1 ∈ B} ⊕ Fin k =>
      UsesEdge (Sum.elim (fun s => first s.1) ent t) a b
  term : ∀ x ∈ B, ExTwo fun t : {s : Start V // s.1 ∈ B} ⊕ Fin k =>
    (Sum.elim (fun s => first s.1) ent t).getLast? = some x ∧
      ∀ i, t ≠ Sum.inl ⟨own i, own_mem i⟩

namespace IsHost

variable {E : OGraph V} {v : V} {B D : Finset V} {k : ℕ} {ε : Bool} {first : Start V → List V}
  {own : Fin k → Start V} {ent : Fin k → List V} {U : Start V ⊕ Fin k → List V}
  {arr : Fin k → Start V}

/-- The system on the union of a host and a unit system. -/
theorem exists_system (H : IsHost E v B D k ε first own ent) (G : IsUnion E v B D)
    (hU : IsUnitSystem G.part v k U) (ha : IsArrivals G.part v U arr) (hε : ∀ i, (arr i).2 = ε) :
    ∃ σ, IsSystem E σ ∧ (∀ i, (σ (own i)).getLast? = (U (Sum.inr i)).getLast?) ∧
      (∀ i, (σ (arr i)).getLast? = (ent i).getLast?) ∧
      (∀ s : Start V, s.1 ∈ B → (∀ i, own i ≠ s) → σ s = first s) ∧
      (∀ s : Start V, s.1 ∈ D → (∀ i, arr i ≠ s) → σ s = U (Sum.inl s)) ∧
      ∀ s : Start V, s.1 ∈ D → U (Sum.inl s) <+: σ s := by
  have hDv : ∀ {x}, x ∈ D → x ≠ v := fun hx e => G.disj _ G.mem (e ▸ hx)
  have hpart : ∀ {x}, x ∈ G.part.verts ∧ x ≠ v ↔ x ∈ D := fun {x} => by
    rw [sub_verts, Finset.mem_insert]
    exact ⟨fun h => h.1.resolve_left h.2, fun h => ⟨Or.inr h, hDv h⟩⟩
  have haD : ∀ i, (arr i).1 ∈ D := fun i => hpart.1 (ha.mem i)
  let f : Start V → List V := fun s => if s.1 ∈ D then U (Sum.inl s) else first s
  have fD : ∀ {s : Start V}, s.1 ∈ D → f s = U (Sum.inl s) := fun h => ite_eq_left h
  have fB : ∀ {s : Start V}, s.1 ∈ B → f s = first s := fun h => ite_eq_right (G.disj _ h)
  let own' : Fin k ⊕ Fin k → E.Port := Sum.elim (fun i => ⟨own i, (G.verts _).2 (Or.inl (H.own_mem i))⟩)
    fun i => ⟨arr i, (G.verts _).2 (Or.inr (haD i))⟩
  let cont : Fin k ⊕ Fin k → List V := Sum.elim (fun i => U (Sum.inr i)) ent
  have hinj : Function.Injective own' := by
    rintro (i | i) (j | j) h
    · exact congrArg Sum.inl (H.own_inj (congrArg Subtype.val h))
    · have h : own i = arr j := congrArg Subtype.val h
      exact absurd (haD j) (by rw [← h]; exact G.disj _ (H.own_mem i))
    · have h : arr i = own j := congrArg Subtype.val h
      exact absurd (haD i) (by rw [h]; exact G.disj _ (H.own_mem j))
    · exact congrArg Sum.inr (ha.inj (congrArg Subtype.val h))
  obtain ⟨σ, h1, h2⟩ := exists_assembled f cont hinj
  -- paths at departures in `E`
  have hdep : ∀ i, IsPathFrom E v (U (Sum.inr i)) := fun i =>
    ⟨(hU.dep_path i).1, (hU.dep_path i).2.1.imp fun _ _ h => h.1, (hU.dep_path i).2.2⟩
  have hdepD : ∀ i, ∀ y ∈ (U (Sum.inr i)).tail, y ∈ D := fun i y hy => hpart.1
    ⟨(hU.dep_path i).mem_verts (Finset.mem_insert_self _ _) y (List.mem_of_mem_tail hy),
      fun e => (hU.dep_path i).notMem_tail (e ▸ hy)⟩
  have hdep' : ∀ i, ∀ y ∈ U (Sum.inr i), y = v ∨ y ∈ D := fun i y hy => by
    rw [(hdep i).eq_cons] at hy
    exact (List.mem_cons.1 hy).imp id (hdepD i y)
  have harmD : ∀ s : Start V, s.1 ∈ D → ∀ y ∈ U (Sum.inl s), y = v ∨ y ∈ D := fun s hs y hy =>
    Finset.mem_insert.1 ((hU.arm s (hpart.2 hs).1 (hpart.2 hs).2).mem_verts (hpart.2 hs).1 y hy)
  have hBE : ∀ {s : Start V}, s.1 ∈ B → s.1 ∈ E.verts := fun h => (G.verts _).2 (Or.inl h)
  have hDE : ∀ {s : Start V}, s.1 ∈ D → s.1 ∈ E.verts := fun h => (G.verts _).2 (Or.inr h)
  -- the path at a port of the assembly
  let P : E.Port ⊕ (Fin k ⊕ Fin k) → List V := Sum.elim (fun s => f s.1) cont
  let iB : {s : Start V // s.1 ∈ B} ⊕ Fin k → E.Port ⊕ (Fin k ⊕ Fin k) :=
    Sum.map (fun s => ⟨s.1, hBE s.2⟩) Sum.inr
  let iD : UPort G.part v k → E.Port ⊕ (Fin k ⊕ Fin k) :=
    Sum.map (fun s => ⟨s.1, hDE (hpart.1 s.2)⟩) Sum.inl
  have PB : ∀ t, P (iB t) = Sum.elim (fun s => first s.1) ent t := by
    rintro (s | i)
    · exact fB s.2
    · rfl
  have PD : ∀ t, P (iD t) = pathAt U t := by
    rintro (s | i)
    · exact fD (hpart.1 s.2)
    · rfl
  have hBD : ∀ t, (∃ t', iB t' = t) ∨ ∃ t', iD t' = t := by
    rintro (⟨s, hs⟩ | i | i)
    · rcases (G.verts _).1 hs with h | h
      · exact Or.inl ⟨Sum.inl ⟨s, h⟩, rfl⟩
      · exact Or.inr ⟨Sum.inl ⟨s, hpart.2 h⟩, rfl⟩
    · exact Or.inr ⟨Sum.inr i, rfl⟩
    · exact Or.inl ⟨Sum.inr i, rfl⟩
  have iB_inj : Function.Injective iB := Sum.map_injective.2
    ⟨fun a b h => Subtype.ext (congrArg (fun z : E.Port => z.1) h), Sum.inr_injective⟩
  have iD_inj : Function.Injective iD := Sum.map_injective.2
    ⟨fun a b h => Subtype.ext (congrArg (fun z : E.Port => z.1) h), Sum.inl_injective⟩
  have memB : ∀ t, ∀ y ∈ P (iB t), y ∈ B := by
    intro t y hy
    rw [PB] at hy
    rcases t with s | i
    · exact H.arm_mem s.1 s.2 y hy
    · exact H.ent_mem i y hy
  have memD : ∀ t, ∀ y ∈ P (iD t), y = v ∨ y ∈ D := by
    intro t y hy
    rw [PD] at hy
    rcases t with s | i
    · exact harmD s.1 (hpart.1 s.2) y hy
    · exact hdep' i y hy
  have hA : IsAssembly E f cont own' σ := by
    refine ⟨hinj, fun s => ?_, ?_, ?_, ?_, fun a b hab => ?_, fun x hx => ?_, h1, h2⟩
    · rcases (G.verts _).1 s.2 with h | h
      · rw [fB h]; exact H.arm _ h
      · rw [fD h]; exact (hU.arm _ (hpart.2 h).1 (hpart.2 h).2).of_sub
    · rintro (i | i)
      · exact ⟨v, (congrArg List.getLast? (fB (H.own_mem i))).trans (H.own_last i), hdep i⟩
      · exact ⟨v, (congrArg List.getLast? (fD (haD i))).trans (ha.last i), H.ent_path i⟩
    · rintro (i | i) y hy hy'
      · have h3 : y ∈ first (own i) := fB (H.own_mem i) ▸ hy'
        exact G.disj y (H.arm_mem _ (H.own_mem i) y h3) (hdepD i y hy)
      · have h3 : y ∈ U (Sum.inl (arr i)) := fD (haD i) ▸ hy'
        have h4 := H.ent_mem i y (List.mem_of_mem_tail hy)
        rcases harmD _ (haD i) y h3 with rfl | h5
        · exact (H.ent_path i).notMem_tail hy
        · exact G.disj y h4 h5
    · rintro (i | i) y hy
      · exact H.own_sign i y (hdepD i y hy)
      · exact H.ent_sign _ (haD i) (hε i) i y hy
    · -- edges
      have cB : a ∈ B → b ∈ B → ExTwo fun t => UsesEdge (P t) a b := fun ha' hb' => by
        refine (H.edge a ha' b hb' hab).of_map iB (fun t ht => by rw [PB]; exact ht)
          (fun t ht => ?_) fun t t' _ _ e => iB_inj e
        rcases hBD t with ⟨t', rfl⟩ | ⟨t', rfl⟩
        · exact ⟨t', by rw [PB] at ht; exact ht, rfl⟩
        · exfalso
          have h3 : ∀ y ∈ B, y ∈ P (iD t') → y = v := fun y h4 h5 =>
            (memD t' y h5).resolve_right (G.disj y h4)
          exact hab.ne ((h3 a ha' ht.mem.1).trans (h3 b hb' ht.mem.2).symm)
      have cD : (a ∈ D ∨ b ∈ D) → a ∈ insert v D → b ∈ insert v D →
          ExTwo fun t => UsesEdge (P t) a b := fun h ha' hb' => by
        have h3 := hU.edge_twice a b ⟨hab, ha', hb'⟩
        rw [← exTwo_iff_natCard] at h3
        refine h3.of_map iD (fun t ht => by rw [PD]; exact ht)
          (fun t ht => ?_) fun t t' _ _ e => iD_inj e
        rcases hBD t with ⟨t', rfl⟩ | ⟨t', rfl⟩
        · exfalso
          rcases h with h | h
          · exact G.disj a (memB t' a ht.mem.1) h
          · exact G.disj b (memB t' b ht.mem.2) h
        · exact ⟨t', by rw [PD] at ht; exact ht, rfl⟩
      rcases (G.verts a).1 (E.adj_mem hab).1 with h3 | h3 <;>
        rcases (G.verts b).1 (E.adj_mem hab).2 with h4 | h4
      · exact cB h3 h4
      · exact cD (Or.inr h4) (by rw [G.adj a h3 b h4 hab]; exact Finset.mem_insert_self _ _)
          (Finset.mem_insert_of_mem h4)
      · exact cD (Or.inl h3) (Finset.mem_insert_of_mem h3)
          (by rw [G.adj b h4 a h3 hab.symm]; exact Finset.mem_insert_self _ _)
      · exact cD (Or.inl h3) (Finset.mem_insert_of_mem h3) (Finset.mem_insert_of_mem h4)
    · -- terminal vertices
      rcases (G.verts x).1 hx with h3 | h3
      · refine (H.term x h3).of_map iB (fun t ht => ⟨by rw [← ht.1]; exact congrArg _ (PB t), ?_⟩)
          (fun t ht => ?_) fun t t' _ _ e => iB_inj e
        · rintro (i | i) e
          · exact ht.2 i (iB_inj (e.trans rfl))
          · rcases t with s | j
            · have h5 : s.1 = arr i := congrArg Subtype.val (Sum.inl_injective e)
              exact G.disj _ s.2 (by rw [h5]; exact haD i)
            · cases e
        · rcases hBD t with ⟨t', rfl⟩ | ⟨t', rfl⟩
          · refine ⟨t', ⟨by rw [← ht.1]; exact (congrArg _ (PB t')).symm, fun i e => ?_⟩, rfl⟩
            exact ht.2 (Sum.inl i) (by rw [e]; rfl)
          · exfalso
            have h4 : (P (iD t')).getLast? = some x := ht.1
            obtain rfl : x = v := (memD t' x (List.mem_of_getLast? h4)).resolve_right (G.disj x h3)
            rw [PD] at h4
            rcases t' with s | i
            · obtain ⟨i, hi⟩ := (ha.iff s.1).2 ⟨s.2.1, s.2.2, h4⟩
              exact ht.2 (Sum.inr i) (congrArg Sum.inl (Subtype.ext hi.symm))
            · exact (hU.dep_path i).last_ne (hU.dep_length i) h4
      · have h4 := hU.term_twice x (hpart.2 h3).1 (hpart.2 h3).2
        rw [← exTwo_iff_natCard] at h4
        refine h4.of_map iD (fun t ht => ⟨by rw [← ht]; exact congrArg _ (PD t), ?_⟩)
          (fun t ht => ?_) fun t t' _ _ e => iD_inj e
        · rintro (i | i) e
          · rcases t with s | j
            · have h5 : s.1 = own i := congrArg Subtype.val (Sum.inl_injective e)
              exact G.disj _ (H.own_mem i) (by rw [← h5]; exact hpart.1 s.2)
            · cases e
          · rcases t with s | j
            · have h5 : s.1 = arr i := congrArg Subtype.val (Sum.inl_injective e)
              have h6 : (U (Sum.inl s.1)).getLast? = some x := ht
              rw [h5, ha.last i] at h6
              exact hDv h3 (Option.some_injective _ h6).symm
            · cases e
        · rcases hBD t with ⟨t', rfl⟩ | ⟨t', rfl⟩
          · exact absurd h3 (G.disj x (memB t' x (List.mem_of_getLast? ht.1)))
          · exact ⟨t', by rw [← ht.1]; exact (congrArg _ (PD t')).symm, rfl⟩
  refine ⟨σ, hA.isSystem, fun i => hA.last_own (Sum.inl i), fun i => hA.last_own (Sum.inr i),
    fun s hs hne => ?_, fun s hs hne => ?_, fun s hs => ?_⟩
  · rw [← fB hs]
    refine hA.eq_first ⟨s, hBE hs⟩ ?_
    rintro (i | i) e
    · exact hne i (congrArg Subtype.val e)
    · have : arr i = s := congrArg Subtype.val e
      exact G.disj _ hs (this ▸ haD i)
  · rw [← fD hs]
    refine hA.eq_first ⟨s, hDE hs⟩ ?_
    rintro (i | i) e
    · have : own i = s := congrArg Subtype.val e
      exact G.disj _ (H.own_mem i) (by rw [this]; exact hs)
    · exact hne i (congrArg Subtype.val e)
  · rw [← fD hs]
    exact hA.first_prefix ⟨s, hDE hs⟩

end IsHost

/-! ### Hosts from a leaf -/

/-- `K` is the ordered graph `B_w` that arises from `B` by adding a leaf `w` at `v`, and in the order
of `E` the interval `D` replaces the vertex `w`. -/
structure IsLeafExt (E K : OGraph V) (v w : V) (B D : Finset V) : Prop where
  verts : ∀ x, x ∈ K.verts ↔ x ∈ B ∨ x = w
  notMem : w ∉ B
  adj : ∀ a ∈ B, ∀ b ∈ B, (K.graph.Adj a b ↔ E.graph.Adj a b)
  leaf : IsLeafAt K v w
  rank : ∀ a ∈ B, ∀ b ∈ B, (K.rank a < K.rank b ↔ E.rank a < E.rank b)
  interval : ∀ b ∈ B, ∀ d ∈ D, (E.rank b < E.rank d ↔ K.rank b < K.rank w)

namespace IsLeafExt

variable {E : OGraph V} {v w : V} {B D : Finset V} {q : Start V} {x y : List V}

omit [DecidableEq V] in
theorem isChain (L : IsLeafExt E K v w B D) {l : List V} (h : l.IsChain K.graph.Adj)
    (hB : ∀ z ∈ l, z ∈ B) : l.IsChain E.graph.Adj := by
  induction l with
  | nil => exact List.isChain_nil
  | cons a l ih =>
    cases l with
    | nil => exact List.isChain_singleton a
    | cons b l =>
      rw [List.isChain_cons_cons] at h ⊢
      exact ⟨(L.adj a (hB _ (by simp)) b (hB _ (by simp))).1 h.1,
        ih h.2 fun z hz => hB z (List.mem_cons_of_mem _ hz)⟩

omit [DecidableEq V] in
theorem isArm (L : IsLeafExt E K v w B D) {s : Start V} {l : List V} (h : IsArm K s l)
    (hs : s.1 ∈ B) (hB : ∀ z ∈ l, z ∈ B) : IsArm E s l := by
  refine ⟨h.1, L.isChain h.isChain hB, h.nodup, fun z hz => ?_⟩
  have h1 := h.sign z hz
  have h2 := hB z (List.mem_of_mem_tail hz)
  obtain ⟨a, _ | _⟩ := s
  · rw [signOK_false] at h1 ⊢; exact (L.rank z h2 a hs).1 h1
  · rw [signOK_true] at h1 ⊢; exact (L.rank a hs z h2).1 h1

omit [DecidableEq V] in
theorem interval' (L : IsLeafExt E K v w B D) (G : IsUnion E v B D) {b d : V} (hb : b ∈ B)
    (hd : d ∈ D) : E.rank d < E.rank b ↔ K.rank w < K.rank b := by
  have h1 := rank_ne ((G.verts b).2 (Or.inl hb)) ((G.verts d).2 (Or.inr hd))
    fun e => G.disj b hb (e ▸ hd)
  have h2 := rank_ne ((L.verts b).2 (Or.inl hb)) ((L.verts w).2 (Or.inr rfl))
    fun e => L.notMem (e ▸ hb)
  have h3 := L.interval b hb d hd
  omega

/-- The host that arises from a system on `B_w`, together with the port correspondence. -/
theorem isHost (L : IsLeafExt E K v w B D) (G : IsUnion E v B D) (hσ : IsSystem K σ)
    (H : IsLeafCut K v w σ q x y) :
    IsHost E v B D 1 (inward K v w).2 (fun s => if s = q then x else σ s) (fun _ => q)
      fun _ => y := by
  have hwK : w ∈ K.verts := (L.verts w).2 (Or.inr rfl)
  have hBK : ∀ {s : Start V}, s.1 ∈ B → s.1 ∈ K.verts := fun h => (L.verts _).2 (Or.inl h)
  have hBw : ∀ {z}, z ∈ B → z ≠ w := fun h e => L.notMem (e ▸ h)
  have hqB : q.1 ∈ B := ((L.verts _).1 H.mem).resolve_right H.ne
  have harm : ∀ s : Start V, s.1 ∈ K.verts → IsArm K s (σ s) := fun s hs => hσ.arm s (by simpa using hs)
  have hx : IsArm K q x := by
    have := harm q H.mem
    rw [H.eq] at this
    exact this.of_append (by rintro rfl; simpa using H.last)
  have hwx : w ∉ x := by
    have := (harm q H.mem).nodup
    rw [H.eq] at this
    intro h
    exact (List.nodup_append.1 this).2.2 w h w (by simp) rfl
  have hI := harm (inward K v w) hwK
  rw [H.inn] at hI
  have hwy : w ∉ y := (List.nodup_cons.1 hI.nodup).1
  have mem_of : ∀ {l : List V}, (∀ z ∈ l, z ∈ K.verts) → w ∉ l → ∀ z ∈ l, z ∈ B := fun h1 h2 z hz =>
    ((L.verts z).1 (h1 z hz)).resolve_right fun e => h2 (e ▸ hz)
  have hxB := mem_of (hx.mem_verts H.mem) hwx
  have hyB := mem_of (fun z hz => hI.mem_verts hwK z (List.mem_cons_of_mem _ hz)) hwy
  have hσB : ∀ s : Start V, s.1 ∈ B → s ≠ q → ∀ z ∈ σ s, z ∈ B := fun s hs hne =>
    mem_of ((harm s (hBK hs)).mem_verts (hBK hs)) fun h => hne (H.unique s (hBK hs) (hBw hs) h)
  -- ports of `K`
  have hK : ∀ s : K.Port, s.1.1 ∈ B ∨ s.1 = inward K v w ∨ s.1 = outward K v w := by
    rintro ⟨⟨z, δ⟩, hz⟩
    rcases (L.verts z).1 hz with h | rfl
    · exact Or.inl h
    · right
      rcases Bool.eq_or_eq_not δ (decide (K.rank z < K.rank v)) with h | h
      · exact Or.inl (by rw [inward, h])
      · exact Or.inr (by rw [outward, h])
  let i : {s : Start V // s.1 ∈ B} ⊕ Fin 1 → K.Port :=
    Sum.elim (fun s => ⟨s.1, hBK s.2⟩) fun _ => ⟨inward K v w, hwK⟩
  have i_inj : Function.Injective i := by
    rintro (s | a) (s' | b) h
    · exact congrArg Sum.inl (Subtype.ext (congrArg (fun z : K.Port => z.1) h))
    · exact absurd (congrArg (fun z : K.Port => z.1.1) h) (hBw s.2)
    · exact absurd (congrArg (fun z : K.Port => z.1.1) h).symm (hBw s'.2)
    · rw [Subsingleton.elim a b]
  have i_surj : ∀ s : K.Port, (∃ t, i t = s) ∨ s.1 = outward K v w := fun s => by
    rcases hK s with h | h | h
    · exact Or.inl ⟨Sum.inl ⟨s.1, h⟩, rfl⟩
    · exact Or.inl ⟨Sum.inr 0, Subtype.ext h.symm⟩
    · exact Or.inr h
  let g : {s : Start V // s.1 ∈ B} ⊕ Fin 1 → List V :=
    Sum.elim (fun s => if s.1 = q then x else σ s.1) fun _ => y
  have hedge : ∀ t, ∀ a ∈ B, ∀ b ∈ B, UsesEdge (σ (i t).1) a b ↔ UsesEdge (g t) a b := by
    rintro (s | j) a ha b hb
    · by_cases hs : s.1 = q
      · change UsesEdge (σ s.1) a b ↔ UsesEdge (if s.1 = q then x else σ s.1) a b
        rw [ite_eq_left hs, hs, H.eq, usesEdge_concat_of_last H.last]
        simp [hBw ha, hBw hb]
      · change UsesEdge (σ s.1) a b ↔ UsesEdge (if s.1 = q then x else σ s.1) a b
        rw [ite_eq_right hs]
    · change UsesEdge (σ (inward K v w)) a b ↔ UsesEdge y a b
      rw [H.inn, List.eq_cons_of_mem_head? H.head, usesEdge_cons_cons]
      simp [hBw ha, hBw hb]
  have hyl : (σ (inward K v w)).getLast? = y.getLast? := by
    rw [H.inn, List.eq_cons_of_mem_head? H.head, List.getLast?_cons_cons]
  refine ⟨fun a b _ => Subsingleton.elim a b, fun _ => hqB, fun s hs => ?_, fun s hs => ?_,
    fun _ => ?_, fun _ => ?_, fun _ => hyB, fun _ d hd => ?_, fun s hs hs' _ z hz => ?_,
    fun a ha b hb hab => ?_, fun z hz => ?_⟩
  · split_ifs with h
    · subst h; exact L.isArm hx hs hxB
    · exact L.isArm (harm s (hBK hs)) hs (hσB s hs h)
  · split_ifs with h
    · exact hxB
    · exact hσB s hs h
  · rw [ite_eq_left rfl]; exact H.last
  · refine ⟨H.head, L.isChain ?_ hyB, (List.nodup_cons.1 hI.nodup).2⟩
    exact hI.isChain.tail
  · have h1 := H.sign_q hσ
    obtain ⟨a, _ | _⟩ := q
    · rw [signOK_false] at h1 ⊢; exact (L.interval' G hqB hd).2 h1
    · rw [signOK_true] at h1 ⊢; exact (L.interval a hqB d hd).2 h1
  · have hz' := List.mem_of_mem_tail hz
    have h1 := hI.sign z hz'
    have h2 := hyB z hz'
    obtain ⟨a, δ⟩ := s
    obtain rfl : δ = (inward K v w).2 := hs'
    rcases h : (inward K v w).2 with _ | _
    · have h3 : inward K v w = (w, false) := Prod.ext rfl h
      rw [h3, signOK_false] at h1
      exact signOK_false.2 ((L.interval z h2 a hs).2 h1)
    · have h3 : inward K v w = (w, true) := Prod.ext rfl h
      rw [h3, signOK_true] at h1
      exact signOK_true.2 ((L.interval' G h2 hs).2 h1)
  · have h1 := hσ.edge_twice a b ((L.adj a ha b hb).2 hab)
    rw [← exTwo_port_iff (p := fun s => UsesEdge (σ s) a b)] at h1
    -- pull back along `i`
    have h2 : ∀ s : K.Port, UsesEdge (σ s.1) a b → ∃ t, i t = s := fun s hs =>
      (i_surj s).resolve_right fun e => by rw [e, H.out] at hs; simp at hs
    obtain ⟨s, s', hne, h3⟩ := h1
    obtain ⟨t, rfl⟩ := h2 s ((h3 _).2 (Or.inl rfl))
    obtain ⟨t', rfl⟩ := h2 s' ((h3 _).2 (Or.inr rfl))
    exact ⟨t, t', fun e => hne (e ▸ rfl), fun u => (hedge u a ha b hb).symm.trans
      ((h3 (i u)).trans (or_congr i_inj.eq_iff i_inj.eq_iff))⟩
  · have h1 := hσ.term_twice z ((L.verts z).2 (Or.inl hz))
    rw [← exTwo_port_iff (p := fun s => (σ s).getLast? = some z)] at h1
    have h2 : ∀ s : K.Port, (σ s.1).getLast? = some z → ∃ t, i t = s := fun s hs =>
      (i_surj s).resolve_right fun e => by
        rw [e, H.out] at hs
        exact hBw hz (Option.some_injective _ hs).symm
    have h4 : ∀ t, (g t).getLast? = some z ∧ (∀ j : Fin 1, t ≠ Sum.inl ⟨q, hqB⟩) ↔
        (σ (i t).1).getLast? = some z := by
      rintro (s | j)
      · by_cases hs : s.1 = q
        · refine iff_of_false (fun h => h.2 0 (congrArg Sum.inl (Subtype.ext hs))) fun h => ?_
          have h : (σ s.1).getLast? = some z := h
          rw [hs, H.eq] at h
          exact hBw hz (by simpa using h.symm)
        · change (if s.1 = q then x else σ s.1).getLast? = some z ∧ _ ↔ (σ s.1).getLast? = some z
          rw [ite_eq_right hs]
          exact and_iff_left fun _ e => hs (congrArg Subtype.val (Sum.inl_injective e))
      · change y.getLast? = some z ∧ _ ↔ (σ (inward K v w)).getLast? = some z
        rw [hyl]
        exact and_iff_left fun _ => by simp
    obtain ⟨s, s', hne, h3⟩ := h1
    obtain ⟨t, rfl⟩ := h2 s ((h3 _).2 (Or.inl rfl))
    obtain ⟨t', rfl⟩ := h2 s' ((h3 _).2 (Or.inr rfl))
    exact ⟨t, t', fun e => hne (e ▸ rfl), fun u => (h4 u).trans
      ((h3 (i u)).trans (or_congr i_inj.eq_iff i_inj.eq_iff))⟩

end IsLeafExt

end Eppdc.Branch
