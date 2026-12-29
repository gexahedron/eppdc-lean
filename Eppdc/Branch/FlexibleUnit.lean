module

public import Eppdc.Branch.Units

/-!
# Units from flexible orders (Lemma `branch:flexible-unit`)

Let `v` be the smallest vertex of `E`, and let the order of `D = E - v` be flexible.  The
neighbours of `v` are divided into `k` nonempty classes by a map `c : V → Fin k`.  Every system on
`D` gives a `k`-fold unit system in which the spokes are swept in decreasing order within every
class.
-/

@[expose] public section

namespace Eppdc.Branch

open Eppdc SimpleGraph PerfMatching Joining

universe u

variable {V : Type u} [DecidableEq V] {E : OGraph V} {v : V} {k : ℕ}

/-- The data of the sweep: `gr j` and `mn j` are the greatest and the smallest neighbour of `v` in
class `j`, and `nx u` is the greatest neighbour of `v` in the class of `u` that is smaller than
`u`. -/
structure IsSweep (E : OGraph V) (v : V) (c : V → Fin k) (gr mn : Fin k → V) (nx : V → V) :
    Prop where
  gr_adj : ∀ j, E.graph.Adj v (gr j)
  gr_class : ∀ j, c (gr j) = j
  gr_max : ∀ j w, E.graph.Adj v w → c w = j → E.rank w ≤ E.rank (gr j)
  mn_adj : ∀ j, E.graph.Adj v (mn j)
  mn_class : ∀ j, c (mn j) = j
  mn_min : ∀ j w, E.graph.Adj v w → c w = j → E.rank (mn j) ≤ E.rank w
  nx_adj : ∀ u, E.graph.Adj v u → u ≠ mn (c u) → E.graph.Adj v (nx u)
  nx_class : ∀ u, E.graph.Adj v u → u ≠ mn (c u) → c (nx u) = c u
  nx_lt : ∀ u, E.graph.Adj v u → u ≠ mn (c u) → E.rank (nx u) < E.rank u
  nx_max : ∀ u, E.graph.Adj v u → u ≠ mn (c u) → ∀ w, E.graph.Adj v w → c w = c u →
    E.rank w < E.rank u → E.rank w ≤ E.rank (nx u)

omit [DecidableEq V] in
theorem exists_isSweep (c : V → Fin k) (hc : ∀ j, ∃ u, E.graph.Adj v u ∧ c u = j) :
    ∃ gr mn nx, IsSweep E v c gr mn nx := by
  classical
  let N : Fin k → Finset V := fun j => E.verts.filter fun w => E.graph.Adj v w ∧ c w = j
  have hN : ∀ j w, w ∈ N j ↔ E.graph.Adj v w ∧ c w = j := fun j w => by
    simp only [N, Finset.mem_filter, and_iff_right_iff_imp]
    exact fun h => (E.adj_mem h.1).2
  have hne : ∀ j, (N j).Nonempty := fun j => let ⟨u, hu⟩ := hc j; ⟨u, (hN j u).2 hu⟩
  choose gr hgr hgr' using fun j => Finset.exists_max_image (N j) E.rank (hne j)
  choose mn hmn hmn' using fun j => Finset.exists_min_image (N j) E.rank (hne j)
  have hnx : ∀ u, ∃ w, E.graph.Adj v u → u ≠ mn (c u) →
      (E.graph.Adj v w ∧ c w = c u ∧ E.rank w < E.rank u ∧ ∀ w', E.graph.Adj v w' → c w' = c u →
        E.rank w' < E.rank u → E.rank w' ≤ E.rank w) := by
    intro u
    by_cases h : E.graph.Adj v u ∧ u ≠ mn (c u)
    · have hlt : E.rank (mn (c u)) < E.rank u := lt_of_le_of_ne
        (hmn' _ u ((hN _ _).2 ⟨h.1, rfl⟩))
        (rank_ne (E.adj_mem ((hN _ _).1 (hmn _)).1).2 (E.adj_mem h.1).2 h.2.symm)
      obtain ⟨w, hw, hw'⟩ := Finset.exists_max_image ((N (c u)).filter fun w => E.rank w < E.rank u)
        E.rank ⟨mn (c u), Finset.mem_filter.2 ⟨hmn _, hlt⟩⟩
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hw
      obtain ⟨h3, h4⟩ := (hN _ _).1 h1
      exact ⟨w, fun _ _ => ⟨h3, h4, h2, fun w' h5 h6 h7 =>
        hw' w' (Finset.mem_filter.2 ⟨(hN _ _).2 ⟨h5, h6⟩, h7⟩)⟩⟩
    · exact ⟨u, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose nx hnx using hnx
  exact ⟨gr, mn, nx, fun j => ((hN _ _).1 (hgr j)).1, fun j => ((hN _ _).1 (hgr j)).2,
    fun j w h1 h2 => hgr' j w ((hN _ _).2 ⟨h1, h2⟩), fun j => ((hN _ _).1 (hmn j)).1,
    fun j => ((hN _ _).1 (hmn j)).2, fun j w h1 h2 => hmn' j w ((hN _ _).2 ⟨h1, h2⟩),
    fun u h1 h2 => (hnx u h1 h2).1, fun u h1 h2 => (hnx u h1 h2).2.1,
    fun u h1 h2 => (hnx u h1 h2).2.2.1, fun u h1 h2 => (hnx u h1 h2).2.2.2⟩

open Classical in
/-- The unit system of the proof of `branch:flexible-unit` that belongs to the system `σ`. -/
noncomputable def sweepUnit (E : OGraph V) (v : V) (c : V → Fin k) (gr mn : Fin k → V) (nx : V → V)
    (σ : Start V → List V) : Start V ⊕ Fin k → List V
  | Sum.inr j => v :: σ (gr j, false)
  | Sum.inl s => if s.2 = false ∧ E.graph.Adj v s.1 then
      (if s.1 = mn (c s.1) then [s.1, v] else s.1 :: v :: σ (nx s.1, false)) else σ s

namespace IsSweep

variable {c : V → Fin k} {gr mn : Fin k → V} {nx : V → V} {σ : Start V → List V}

section

variable (H : IsSweep E v c gr mn nx) (hv : IsFirst E v)

theorem unit_dep (j : Fin k) : sweepUnit E v c gr mn nx σ (Sum.inr j) = v :: σ (gr j, false) := rfl

include H in
theorem unit_mn (j : Fin k) :
    sweepUnit E v c gr mn nx σ (Sum.inl (mn j, false)) = [mn j, v] := by
  simp [sweepUnit, H.mn_adj, H.mn_class]

theorem unit_spoke {u : V} (h : E.graph.Adj v u) (h' : u ≠ mn (c u)) :
    sweepUnit E v c gr mn nx σ (Sum.inl (u, false)) = u :: v :: σ (nx u, false) := by
  simp [sweepUnit, h, h']

theorem unit_other {s : Start V} (h : ¬ (s.2 = false ∧ E.graph.Adj v s.1)) :
    sweepUnit E v c gr mn nx σ (Sum.inl s) = σ s := by
  simp only [sweepUnit, ite_eq_right h]

/-- The arrivals. -/
def arr (mn : Fin k → V) (j : Fin k) : Start V := (mn j, false)

/-- A start is an arrival, or a start of a further spoke, or none of both. -/
theorem start_cases (s : Start V) : (∃ j, s = arr mn j) ∨
    (∃ u, s = (u, false) ∧ E.graph.Adj v u ∧ u ≠ mn (c u)) ∨
    ¬ (s.2 = false ∧ E.graph.Adj v s.1) := by
  obtain ⟨u, ε⟩ := s
  by_cases h : ε = false ∧ E.graph.Adj v u
  · obtain ⟨rfl, h⟩ := h
    by_cases h' : u = mn (c u)
    · exact Or.inl ⟨c u, by rw [arr, ← h']⟩
    · exact Or.inr (Or.inl ⟨u, rfl, h, h'⟩)
  · exact Or.inr (Or.inr h)

include H in
omit [DecidableEq V] in
theorem arr_injective : Function.Injective (arr mn) := fun i j h => by
  rw [← H.mn_class i, ← H.mn_class j, (Prod.mk.inj h).1]

omit [DecidableEq V] in
theorem nbr_mem {u : V} (h : E.graph.Adj v u) : u ∈ E.verts ∧ u ≠ v := ⟨(E.adj_mem h).2, h.ne'⟩

/-- The start of `D` whose arm is the last part of the path at a port of the main group. -/
noncomputable def follow (H : IsSweep E v c gr mn nx) (x : MainPort E v (arr mn)) : (delVert E v).Port :=
  open Classical in
  match x with
  | ⟨Sum.inr j, _⟩ => ⟨(gr j, false), Finset.mem_erase.2 (nbr_mem (H.gr_adj j)).symm⟩
  | ⟨Sum.inl s, hs⟩ => if h : s.1.2 = false ∧ E.graph.Adj v s.1.1 then
      ⟨(nx s.1.1, false), Finset.mem_erase.2 (nbr_mem (H.nx_adj _ h.2 fun e =>
        hs (c s.1.1) (congrArg Sum.inl (Prod.ext e h.1)))).symm⟩
      else ⟨s.1, Finset.mem_erase.2 s.2.symm⟩

theorem follow_dep (j : Fin k) (h) : (follow H ⟨Sum.inr j, h⟩).1 = (gr j, false) := rfl

theorem follow_spoke {s : {s : Start V // s.1 ∈ E.verts ∧ s.1 ≠ v}} (hs) {u : V}
    (e : s.1 = (u, false)) (h : E.graph.Adj v u) :
    (follow H ⟨Sum.inl s, hs⟩).1 = (nx u, false) := by
  obtain ⟨s, hs'⟩ := s
  obtain rfl : s = (u, false) := e
  simp only [follow, h, and_self, dite_true]

theorem follow_other {s : {s : Start V // s.1 ∈ E.verts ∧ s.1 ≠ v}} (hs)
    (h : ¬ (s.1.2 = false ∧ E.graph.Adj v s.1.1)) : (follow H ⟨Sum.inl s, hs⟩).1 = s.1 := by
  simp only [follow, dite_eq_right h]

include H in
omit [DecidableEq V] in
theorem gr_ne_nx {u : V} (h : E.graph.Adj v u) (h' : u ≠ mn (c u)) (j : Fin k) : gr j ≠ nx u := by
  intro e
  have h1 := H.nx_class u h h'
  rw [← e, H.gr_class] at h1
  have h2 := H.gr_max j u h h1.symm
  have h3 := H.nx_lt u h h'
  rw [← e] at h3
  omega

include H in
omit [DecidableEq V] in
theorem nx_inj {u w : V} (h : E.graph.Adj v u) (h' : u ≠ mn (c u)) (g : E.graph.Adj v w)
    (g' : w ≠ mn (c w)) (e : nx u = nx w) : u = w := by
  have hc : c u = c w := by rw [← H.nx_class u h h', ← H.nx_class w g g', e]
  by_contra hne
  have h1 := rank_ne (E.adj_mem h).2 (E.adj_mem g).2 hne
  have h2 := H.nx_lt u h h'
  have h3 := H.nx_lt w g g'
  rcases lt_or_gt_of_ne h1 with h4 | h4
  · have := H.nx_max w g g' u h hc h4
    rw [← e] at this; omega
  · have := H.nx_max u h h' w g hc.symm h4
    rw [e] at this; omega

theorem follow_bijective : Function.Bijective (follow H) := by
  constructor
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ e
    have e := congrArg (fun z : (delVert E v).Port => z.1) e
    refine Subtype.ext ?_
    rcases x with s | i <;> rcases y with t | j
    · have sm : ∀ j, s.1 ≠ arr mn j := fun j e => hx j (congrArg Sum.inl e)
      have tm : ∀ j, t.1 ≠ arr mn j := fun j e => hy j (congrArg Sum.inl e)
      refine congrArg Sum.inl (Subtype.ext ?_)
      rcases (start_cases (E := E) (v := v) (c := c) s.1).resolve_left
        (fun ⟨j, h⟩ => sm j h) with ⟨u, h1, h2, h3⟩ | h1 <;>
      rcases (start_cases (E := E) (v := v) (c := c) t.1).resolve_left
        (fun ⟨j, h⟩ => tm j h) with ⟨w, g1, g2, g3⟩ | g1
      · rw [follow_spoke H _ h1 h2, follow_spoke H _ g1 g2] at e
        rw [h1, g1, H.nx_inj h2 h3 g2 g3 (Prod.mk.inj e).1]
      · rw [follow_spoke H _ h1 h2, follow_other H _ g1] at e
        exact absurd (by rw [← e]; exact ⟨rfl, H.nx_adj u h2 h3⟩) g1
      · rw [follow_spoke H _ g1 g2, follow_other H _ h1] at e
        exact absurd (by rw [e]; exact ⟨rfl, H.nx_adj w g2 g3⟩) h1
      · rwa [follow_other H _ g1, follow_other H _ h1] at e
    · exfalso
      have sm : ∀ j, s.1 ≠ arr mn j := fun j e => hx j (congrArg Sum.inl e)
      rcases (start_cases (E := E) (v := v) (c := c) s.1).resolve_left
        (fun ⟨j, h⟩ => sm j h) with ⟨u, h1, h2, h3⟩ | h1
      · rw [follow_spoke H _ h1 h2, follow_dep] at e
        exact H.gr_ne_nx h2 h3 j (Prod.mk.inj e).1.symm
      · rw [follow_other H _ h1, follow_dep] at e
        exact h1 (by rw [e]; exact ⟨rfl, H.gr_adj j⟩)
    · exfalso
      have tm : ∀ j, t.1 ≠ arr mn j := fun j e => hy j (congrArg Sum.inl e)
      rcases (start_cases (E := E) (v := v) (c := c) t.1).resolve_left
        (fun ⟨j, h⟩ => tm j h) with ⟨u, h1, h2, h3⟩ | h1
      · rw [follow_spoke H _ h1 h2, follow_dep] at e
        exact H.gr_ne_nx h2 h3 i (Prod.mk.inj e).1
      · rw [follow_other H _ h1, follow_dep] at e
        exact h1 (by rw [← e]; exact ⟨rfl, H.gr_adj i⟩)
    · rw [follow_dep, follow_dep] at e
      exact congrArg Sum.inr (by rw [← H.gr_class i, ← H.gr_class j, (Prod.mk.inj e).1])
  · rintro ⟨s, hs⟩
    have hs' := (Finset.mem_erase.1 hs).symm
    by_cases h : s.2 = false ∧ E.graph.Adj v s.1
    · obtain ⟨u, ε⟩ := s
      obtain ⟨rfl, h⟩ := h
      change E.graph.Adj v u at h
      by_cases h1 : u = gr (c u)
      · refine ⟨⟨Sum.inr (c u), mainPort_departure _ _⟩, Subtype.ext ?_⟩
        change (gr (c u), false) = (u, false)
        rw [← h1]
      · -- the next greater neighbour in the class
        classical
        obtain ⟨w, hw, hw'⟩ := Finset.exists_min_image (E.verts.filter fun w => E.graph.Adj v w ∧
          c w = c u ∧ E.rank u < E.rank w) E.rank ⟨gr (c u), Finset.mem_filter.2
            ⟨(E.adj_mem (H.gr_adj _)).2, H.gr_adj _, H.gr_class _,
              lt_of_le_of_ne (H.gr_max _ u h rfl)
                (rank_ne (E.adj_mem h).2 (E.adj_mem (H.gr_adj _)).2 h1)⟩⟩
        obtain ⟨hw1, hw2, hw3, hw4⟩ := Finset.mem_filter.1 hw
        have h2 : w ≠ mn (c w) := fun e => by
          have := H.mn_min (c w) u h hw3.symm
          rw [← e] at this; omega
        refine ⟨⟨Sum.inl ⟨(w, false), nbr_mem hw2⟩, fun j e => h2 ?_⟩, Subtype.ext ?_⟩
        · have : w = mn j := (Prod.mk.inj (Sum.inl_injective e)).1
          rw [this, H.mn_class]
        · rw [follow_spoke H _ rfl hw2]
          refine Prod.ext ?_ rfl
          by_contra hne
          have h3 := H.nx_max w hw2 h2 u h hw3.symm hw4
          have h4 := H.nx_adj w hw2 h2
          have h5 := rank_ne (E.adj_mem h).2 (E.adj_mem h4).2 (Ne.symm hne)
          have h6 := hw' (nx w) (Finset.mem_filter.2 ⟨(E.adj_mem h4).2, h4,
            (H.nx_class w hw2 h2).trans hw3, by omega⟩)
          have h7 := H.nx_lt w hw2 h2
          omega
    · refine ⟨⟨Sum.inl ⟨s, hs'⟩, fun j e => h ?_⟩, Subtype.ext ?_⟩
      · obtain rfl : s = arr mn j := Sum.inl_injective e
        exact ⟨rfl, H.mn_adj j⟩
      · rw [follow_other H _ h]

variable (hσ : IsSystem (delVert E v) σ)

include hσ in
theorem arm_of (s : (delVert E v).Port) :
    IsArm E s.1 (σ s.1) ∧ v ∉ σ s.1 := by
  have h := hσ.arm s.1 (OGraph.mem_starts.2 s.2)
  exact ⟨h.of_sub, fun hm => Finset.notMem_erase v _ (h.mem_verts s.2 v hm)⟩

/-- The path at a port of the main group is a path `q` that ends at `v`, or empty, followed by the
arm of `σ` at the following start. -/
theorem unit_main (x : MainPort E v (arr mn)) :
    ∃ q, pathAt (sweepUnit E v c gr mn nx σ) x.1 = q ++ σ (follow H x).1 ∧
      ((q = [] ∧ ∃ s, x.1 = Sum.inl s ∧ (follow H x).1 = s.1 ∧
          ¬ (s.1.2 = false ∧ E.graph.Adj v s.1.1)) ∨
        ((∃ i, E.graph.Adj v i ∧ (follow H x).1 = (i, false)) ∧
          ((q = [v] ∧ ∃ j, x.1 = Sum.inr j) ∨
            ∃ u, ∃ s, x.1 = Sum.inl s ∧ s.1 = (u, false) ∧ E.graph.Adj v u ∧ u ≠ mn (c u) ∧
              q = [u, v]))) := by
  obtain ⟨x, hx⟩ := x
  rcases x with s | j
  · have sm : ∀ j, s.1 ≠ arr mn j := fun j e => hx j (congrArg Sum.inl e)
    rcases (start_cases (E := E) (v := v) (c := c) s.1).resolve_left
        (fun ⟨j, h⟩ => sm j h) with ⟨u, h1, h2, h3⟩ | h1
    · refine ⟨[u, v], ?_, Or.inr ⟨⟨nx u, H.nx_adj u h2 h3, follow_spoke H _ h1 h2⟩,
        Or.inr ⟨u, s, rfl, h1, h2, h3, rfl⟩⟩⟩
      rw [follow_spoke H _ h1 h2, pathAt_inl, h1, unit_spoke h2 h3]; rfl
    · refine ⟨[], ?_, Or.inl ⟨rfl, s, rfl, follow_other H _ h1, h1⟩⟩
      rw [follow_other H _ h1, pathAt_inl, unit_other h1]; rfl
  · refine ⟨[v], ?_, Or.inr ⟨⟨gr j, H.gr_adj j, follow_dep H j _⟩, Or.inl ⟨rfl, j, rfl⟩⟩⟩
    rw [follow_dep]; rfl

include hσ in
theorem main_last (x : MainPort E v (arr mn)) :
    (pathAt (sweepUnit E v c gr mn nx σ) x.1).getLast? = (σ (follow H x).1).getLast? := by
  obtain ⟨q, h, -⟩ := unit_main (σ := σ) H x
  rw [h, List.getLast?_append_of_ne_nil _ (arm_of hσ _).1.ne_nil]

include hσ in
/-- An edge of `D` is used by a path of the main group iff it is used by the following arm. -/
theorem main_edge (x : MainPort E v (arr mn)) {a b : V} (ha : a ≠ v) (hb : b ≠ v) :
    UsesEdge (pathAt (sweepUnit E v c gr mn nx σ) x.1) a b ↔
      UsesEdge (σ (follow H x).1) a b := by
  obtain ⟨q, h, h'⟩ := unit_main (σ := σ) H x
  have h1 := (arm_of hσ (follow H x)).1.eq_cons
  rw [h]
  rcases h' with ⟨rfl, -⟩ | ⟨⟨i, hi, hi'⟩, ⟨rfl, -⟩ | ⟨u, s, -, -, -, -, rfl⟩⟩
  · rfl
  · rw [h1]
    simp [ha, hb]
  · rw [h1]
    simp [ha, hb]

include hσ in
/-- The spoke `vi` lies on a path of the main group iff the port is `i⁻` or the following start is
`i⁻`. -/
theorem main_spoke (x : MainPort E v (arr mn)) {i : V} (hi : E.graph.Adj v i) :
    UsesEdge (pathAt (sweepUnit E v c gr mn nx σ) x.1) v i ↔
      x.1 = Sum.inl ⟨(i, false), nbr_mem hi⟩ ∨ (follow H x).1 = (i, false) := by
  obtain ⟨q, h, h'⟩ := unit_main (σ := σ) H x
  have hno : ¬ UsesEdge (σ (follow H x).1) v i := fun e => (arm_of hσ _).2 e.mem.1
  have h1 := (arm_of hσ (follow H x)).1.eq_cons
  rw [h]
  rcases h' with ⟨rfl, s, h2, h3, h4⟩ | ⟨⟨i', hi1, hi2⟩, ⟨rfl, j, h2⟩ | ⟨u, s, h2, h3, h4, h5, rfl⟩⟩
  · refine iff_of_false hno ?_
    rintro (e | e)
    · rw [h2] at e
      apply h4
      rw [Sum.inl_injective e]; exact ⟨rfl, hi⟩
    · apply h4
      rw [← h3, e]; exact ⟨rfl, hi⟩
  · rw [hi2] at h1 hno ⊢
    rw [h1] at hno ⊢
    have hne : ¬ (i = v) := hi.ne'
    rw [h2, List.singleton_append, usesEdge_cons_cons]
    simp only [hno, hne, or_false, and_false, true_and, false_or, reduceCtorEq, Prod.mk.injEq,
      and_true]
    exact eq_comm
  · rw [hi2] at h1 hno ⊢
    rw [h1] at hno ⊢
    have hne : ¬ (i = v) := hi.ne'
    have hne' : ¬ (v = u) := h4.ne
    have hs : Sum.inl s = (Sum.inl ⟨(i, false), nbr_mem hi⟩ : UPort E v k) ↔ i = u := by
      rw [Sum.inl.injEq, Subtype.ext_iff, h3]
      simp only [Prod.mk.injEq, and_true]
      exact eq_comm
    rw [h2, hs, List.cons_append, List.singleton_append, usesEdge_cons_cons, usesEdge_cons_cons]
    simp only [hno, hne, hne', or_false, and_false, true_and, false_or, Prod.mk.injEq,
      and_true]
    exact or_congr Iff.rfl eq_comm

/-- A port is an arrival or belongs to the main group. -/
theorem port_cases' (H : IsSweep E v c gr mn nx) (x : UPort E v k) :
    (∃ j, x = Sum.inl ⟨arr mn j, nbr_mem (H.mn_adj j)⟩) ∨ ∃ y : MainPort E v (arr mn), y.1 = x := by
  by_cases h : ∃ i, Sum.map Subtype.val id x = Sum.inl (arr mn i)
  · obtain ⟨i, hi⟩ := h
    rcases x with s | j
    · exact Or.inl ⟨i, congrArg Sum.inl (Subtype.ext (Sum.inl_injective hi))⟩
    · cases hi
  · push Not at h
    exact Or.inr ⟨⟨x, h⟩, rfl⟩

omit [DecidableEq V] in
theorem arrival_ne (H : IsSweep E v c gr mn nx) (j : Fin k) (y : MainPort E v (arr mn)) :
    (Sum.inl ⟨arr mn j, nbr_mem (H.mn_adj j)⟩ : UPort E v k) ≠ y.1 := fun e =>
  y.2 j (by rw [← e]; rfl)

include H hσ in
theorem isArrivals : IsArrivals E v (sweepUnit E v c gr mn nx σ) (arr mn) where
  inj := H.arr_injective
  iff s := by
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨(nbr_mem (H.mn_adj j)).1, (nbr_mem (H.mn_adj j)).2, by rw [arr, H.unit_mn]; rfl⟩
    · rintro ⟨h1, h2, h3⟩
      rcases H.port_cases' (Sum.inl ⟨s, h1, h2⟩) with ⟨j, hj⟩ | ⟨y, hy⟩
      · exact ⟨j, congrArg Subtype.val (Sum.inl_injective hj).symm⟩
      · exfalso
        have h4 := main_last H hσ y
        rw [hy] at h4
        have h5 : (σ (follow H y).1).getLast? = some v := h4.symm.trans h3
        exact (arm_of hσ _).2 (List.mem_of_getLast? h5)

include H hv hσ in
theorem isUnitSystem : IsUnitSystem E v k (sweepUnit E v c gr mn nx σ) := by
  have hbij := H.follow_bijective
  -- transport of two members of the main group
  have hmain : ∀ p : UPort E v k → Prop, ∀ p' : (delVert E v).Port → Prop, ExTwo p' →
      (∀ j, ¬ p (Sum.inl ⟨arr mn j, nbr_mem (H.mn_adj j)⟩)) →
      (∀ y : MainPort E v (arr mn), p y.1 ↔ p' (follow H y)) → Nat.card {x // p x} = 2 := by
    intro p p' h h1 h2
    rw [← exTwo_iff_natCard]
    refine h.of_map (fun s => ((Equiv.ofBijective _ hbij).symm s).1) (fun s hs => ?_)
      (fun x hx => ?_) fun s t _ _ e => ?_
    · rw [h2]
      have h3 : follow H ((Equiv.ofBijective _ hbij).symm s) = s :=
        (Equiv.ofBijective _ hbij).apply_symm_apply s
      rw [h3]; exact hs
    · rcases H.port_cases' x with ⟨j, rfl⟩ | ⟨y, rfl⟩
      · exact absurd hx (h1 j)
      · exact ⟨follow H y, (h2 y).1 hx,
          congrArg Subtype.val ((Equiv.ofBijective _ hbij).symm_apply_apply y)⟩
    · exact (Equiv.ofBijective _ hbij).symm.injective (Subtype.ext e)
  have hspoke : ∀ i, E.graph.Adj v i →
      Nat.card {x : UPort E v k // UsesEdge (pathAt (sweepUnit E v c gr mn nx σ) x) v i} = 2 := by
    intro i hi
    rw [← exTwo_iff_natCard]
    obtain ⟨y, hy⟩ := hbij.2 ⟨(i, false), Finset.mem_erase.2 (nbr_mem hi).symm⟩
    have hy' : (follow H y).1 = (i, false) := congrArg Subtype.val hy
    have hne : (Sum.inl ⟨(i, false), nbr_mem hi⟩ : UPort E v k) ≠ y.1 := by
      intro e
      obtain ⟨q, -, h⟩ := unit_main (σ := σ) H y
      rcases h with ⟨-, s, h1, h2, h3⟩ | ⟨-, ⟨-, j, h1⟩ | ⟨u, s, h1, h2, h3, h4, -⟩⟩
      · rw [h2] at hy'; exact h3 (by rw [hy']; exact ⟨rfl, hi⟩)
      · rw [h1] at e; cases e
      · obtain rfl : i = u := by
          have := congrArg Subtype.val (Sum.inl_injective (e.trans h1))
          exact (Prod.mk.inj (this.trans h2)).1
        have h5 := H.nx_lt i h3 h4
        have : (follow H y).1 = (nx i, false) := by
          obtain ⟨y, hy2⟩ := y
          obtain rfl : y = Sum.inl s := h1
          exact follow_spoke H _ h2 h3
        rw [hy'] at this
        rw [← (Prod.mk.inj this).1] at h5
        omega
    refine ⟨_, y.1, hne, fun x => ?_⟩
    rcases H.port_cases' x with ⟨j, rfl⟩ | ⟨z, rfl⟩
    · have h1 : pathAt (sweepUnit E v c gr mn nx σ)
          (Sum.inl ⟨arr mn j, nbr_mem (H.mn_adj j)⟩ : UPort E v k) = [mn j, v] := H.unit_mn j
      change UsesEdge (pathAt _ _) v i ↔ _
      rw [h1]
      have h2 : ¬ i = v := hi.ne'
      have h3 : ¬ v = mn j := (H.mn_adj j).ne
      have h4 : (Sum.inl ⟨arr mn j, nbr_mem (H.mn_adj j)⟩ : UPort E v k) =
          Sum.inl ⟨(i, false), nbr_mem hi⟩ ↔ i = mn j := by
        rw [Sum.inl.injEq, Subtype.ext_iff]
        simp only [arr, Prod.mk.injEq, and_true]
        exact eq_comm
      rw [h4]
      simp only [usesEdge_cons_cons, not_usesEdge_singleton, or_false, h2, h3, and_false, false_or,
        true_and, H.arrival_ne j y]
    · change UsesEdge (pathAt _ _) v i ↔ _
      rw [main_spoke H hσ z hi]
      refine or_congr Iff.rfl ⟨fun h => ?_, fun h => by rw [Subtype.ext h, hy']⟩
      exact congrArg Subtype.val (hbij.1 (Subtype.ext (h.trans hy'.symm)))
  have hDadj : ∀ {j}, (follow H ⟨Sum.inr j, mainPort_departure _ j⟩).1 = (gr j, false) := fun {j} => rfl
  refine ⟨fun j => ?_, fun j => ?_, fun s hs hsv => ?_, fun a b hab => ?_, fun u hu huv => ?_, ?_⟩
  · -- the paths at the departures
    obtain ⟨h1, h2⟩ := arm_of hσ (follow H ⟨Sum.inr j, mainPort_departure _ j⟩)
    rw [hDadj] at h1 h2
    refine ⟨rfl, ?_, List.nodup_cons.2 ⟨h2, h1.nodup⟩⟩
    rw [unit_dep, h1.eq_cons]
    exact List.isChain_cons_cons.2 ⟨H.gr_adj j, by rw [← h1.eq_cons]; exact h1.isChain⟩
  · obtain ⟨h1, h2⟩ := arm_of hσ (follow H ⟨Sum.inr j, mainPort_departure _ j⟩)
    rw [hDadj] at h1
    rw [unit_dep, h1.eq_cons]; simp
  · rcases start_cases (E := E) (v := v) (c := c) (mn := mn) s with ⟨j, rfl⟩ | ⟨u, rfl, h1, h2⟩ | h
    · rw [arr, H.unit_mn]
      exact isArm_pair.2 ⟨(H.mn_adj j).symm, signOK_false.2
        (hv.lt (nbr_mem (H.mn_adj j)).1 (nbr_mem (H.mn_adj j)).2)⟩
    · rw [unit_spoke h1 h2]
      have h3 := H.nx_adj u h1 h2
      obtain ⟨h4, h5⟩ := arm_of hσ ⟨(nx u, false), Finset.mem_erase.2 (nbr_mem h3).symm⟩
      dsimp only at h4 h5
      refine isArm_cons.2 ⟨rfl, List.isChain_cons_cons.2 ⟨h1.symm, ?_⟩,
        List.nodup_cons.2 ⟨h5, h4.nodup⟩, fun w hw => signOK_false.2 ?_⟩
      · rw [h4.eq_cons]
        exact List.isChain_cons_cons.2 ⟨h3, by rw [← h4.eq_cons]; exact h4.isChain⟩
      · have h6 := H.nx_lt u h1 h2
        rcases List.mem_cons.1 hw with rfl | hw
        · exact hv.lt hs hsv
        · rw [h4.eq_cons] at hw
          rcases List.mem_cons.1 hw with rfl | hw
          · exact h6
          · have := signOK_false.1 (h4.sign w hw)
            omega
    · rw [unit_other h]
      exact (arm_of hσ ⟨s, Finset.mem_erase.2 ⟨hsv, hs⟩⟩).1
  · by_cases ha : a = v
    · subst ha; exact hspoke b hab
    by_cases hb : b = v
    · subst hb
      rw [← hspoke a hab.symm]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun x => usesEdge_comm)
    refine hmain _ (fun s => UsesEdge (σ s.1) a b) ?_ (fun j => ?_) fun y => main_edge H hσ y ha hb
    · rw [exTwo_port_iff (p := fun s => UsesEdge (σ s) a b)]
      exact hσ.edge_twice a b ⟨hab, Finset.mem_erase.2 ⟨ha, (E.adj_mem hab).1⟩,
        Finset.mem_erase.2 ⟨hb, (E.adj_mem hab).2⟩⟩
    · have h1 : pathAt (sweepUnit E v c gr mn nx σ)
          (Sum.inl ⟨arr mn j, nbr_mem (H.mn_adj j)⟩ : UPort E v k) = [mn j, v] := H.unit_mn j
      rw [h1]; simp [ha, hb]
  · refine hmain _ (fun s => (σ s.1).getLast? = some u) ?_ (fun j => ?_) fun y => ?_
    · rw [exTwo_port_iff (p := fun s => (σ s).getLast? = some u)]
      exact hσ.term_twice u (Finset.mem_erase.2 ⟨huv, hu⟩)
    · have h1 : pathAt (sweepUnit E v c gr mn nx σ)
          (Sum.inl ⟨arr mn j, nbr_mem (H.mn_adj j)⟩ : UPort E v k) = [mn j, v] := H.unit_mn j
      rw [h1]; simpa using huv.symm
    · rw [main_last H hσ y]
  · have ha := H.isArrivals hσ
    rw [Nat.card_congr (Equiv.ofBijective (fun j : Fin k => (⟨Sum.inl ⟨arr mn j,
      nbr_mem (H.mn_adj j)⟩, ha.last j⟩ : {x : UPort E v k //
        (pathAt (sweepUnit E v c gr mn nx σ) x).getLast? = some v})) ⟨fun i j e => H.arr_injective
        (congrArg Subtype.val (Sum.inl_injective (congrArg Subtype.val e))), ?_⟩).symm,
      Nat.card_eq_fintype_card, Fintype.card_fin]
    rintro ⟨x, hx⟩
    rcases H.port_cases' x with ⟨j, rfl⟩ | ⟨y, rfl⟩
    · exact ⟨j, rfl⟩
    · rw [main_last H hσ y] at hx
      exact absurd (List.mem_of_getLast? hx) (arm_of hσ _).2

end

end IsSweep

/-- **Lemma `branch:flexible-unit` (Units from flexible orders)**, for a division of the neighbours
of `v` into `k` nonempty classes. -/
theorem exists_fixedUnit_of_classes (hv : IsFirst E v) (hD : IsFlexible (delVert E v))
    (c : V → Fin k) (hc : ∀ j, ∃ u, E.graph.Adj v u ∧ c u = j) :
    ∃ (𝔘 : Set (Start V ⊕ Fin k → List V)) (mn : Fin k → V),
      (∀ j, E.graph.Adj v (mn j) ∧ c (mn j) = j ∧
        ∀ w, E.graph.Adj v w → c w = j → E.rank (mn j) ≤ E.rank w) ∧
      IsFixedUnit E v k 𝔘 fun j => (mn j, false) := by
  obtain ⟨gr, mn, nx, H⟩ := exists_isSweep c hc
  refine ⟨{U | ∃ σ, IsSystem (delVert E v) σ ∧ U = sweepUnit E v c gr mn nx σ}, mn,
    fun j => ⟨H.mn_adj j, H.mn_class j, H.mn_min j⟩, ?_, ?_, ?_, ?_⟩
  · obtain ⟨σ, hσ, -⟩ := hD (delVert E v).flipMatching
    exact ⟨_, σ, hσ, rfl⟩
  · rintro _ ⟨σ, hσ, rfl⟩; exact H.isUnitSystem hv hσ
  · rintro _ ⟨σ, hσ, rfl⟩; exact H.isArrivals hσ
  · let e := Equiv.ofBijective _ H.follow_bijective
    refine Flexible.mono ?_ ((flexible_preimage_map e).2 (isFlexible_iff.1 hD))
    rintro A ⟨σ, hσ, hA⟩
    refine ⟨_, ⟨σ, hσ, rfl⟩, fun x => ?_⟩
    have h1 : IsSweep.follow H (A.mate x) = hσ.terminalMatching.mate (IsSweep.follow H x) := by
      rw [← hA]; exact (map_mate_apply e A x).symm
    exact ((IsSweep.main_last H hσ _).trans (by rw [h1, IsSystem.getLast?_mate])).trans
      (IsSweep.main_last H hσ x).symm

/-- **Lemma `branch:flexible-unit` (i).**  If the order of `D = E - v` is flexible and `v` has a
neighbour, then there is a single unit with a fixed arrival on `v, D`. -/
theorem exists_single_of_isFlexible (hv : IsFirst E v) (hD : IsFlexible (delVert E v))
    (hN : ∃ u, E.graph.Adj v u) : ∃ 𝔘 arr, IsFixedUnit E v 1 𝔘 arr := by
  obtain ⟨𝔘, mn, -, h⟩ := exists_fixedUnit_of_classes hv hD (fun _ => (0 : Fin 1)) fun j =>
    let ⟨u, hu⟩ := hN; ⟨u, hu, Subsingleton.elim _ _⟩
  exact ⟨𝔘, _, h⟩

/-- **Lemma `branch:flexible-unit` (ii).**  If the order of `D = E - v` is flexible and the set of
the neighbours of `v` is divided into two nonempty sets `N₁` and `N₂`, then there is a double unit
with fixed arrivals on `v, D`, whose arrivals are the negative starts of the smallest vertices
`m₁` of `N₁` and `m₂` of `N₂`. -/
theorem exists_double_of_isFlexible (hv : IsFirst E v) (hD : IsFlexible (delVert E v))
    {N₁ N₂ : Finset V} (hN : ∀ u, E.graph.Adj v u ↔ u ∈ N₁ ∨ u ∈ N₂) (hd : Disjoint N₁ N₂)
    {m₁ m₂ : V} (h₁ : m₁ ∈ N₁) (h₂ : m₂ ∈ N₂) (hm₁ : ∀ u ∈ N₁, E.rank m₁ ≤ E.rank u)
    (hm₂ : ∀ u ∈ N₂, E.rank m₂ ≤ E.rank u) :
    ∃ 𝔘, IsFixedUnit E v 2 𝔘 ![(m₁, false), (m₂, false)] := by
  have hd' : ∀ {u}, u ∈ N₂ → u ∉ N₁ := fun h h' => Finset.disjoint_left.1 hd h' h
  let c : V → Fin 2 := fun u => if u ∈ N₁ then 0 else 1
  have c1 : ∀ {u}, u ∈ N₁ → c u = 0 := fun h => ite_eq_left h
  have c2 : ∀ {u}, u ∉ N₁ → c u = 1 := fun h => ite_eq_right h
  obtain ⟨𝔘, mn, hmn, h⟩ := exists_fixedUnit_of_classes hv hD c (by
    intro j
    fin_cases j
    · exact ⟨m₁, (hN _).2 (Or.inl h₁), c1 h₁⟩
    · exact ⟨m₂, (hN _).2 (Or.inr h₂), c2 (hd' h₂)⟩)
  have e1 : mn 0 = m₁ := by
    obtain ⟨g1, g2, g3⟩ := hmn 0
    have g4 : mn 0 ∈ N₁ := by
      by_contra h; rw [c2 h] at g2; exact absurd g2 (by decide)
    exact E.rank_injOn (E.adj_mem g1).2 (E.adj_mem ((hN m₁).2 (Or.inl h₁))).2
      (le_antisymm (g3 m₁ ((hN _).2 (Or.inl h₁)) (c1 h₁)) (hm₁ _ g4))
  have e2 : mn 1 = m₂ := by
    obtain ⟨g1, g2, g3⟩ := hmn 1
    have g4 : mn 1 ∉ N₁ := by
      intro h; rw [c1 h] at g2; exact absurd g2 (by decide)
    exact E.rank_injOn (E.adj_mem g1).2 (E.adj_mem ((hN m₂).2 (Or.inr h₂))).2
      (le_antisymm (g3 m₂ ((hN _).2 (Or.inr h₂)) (c2 (hd' h₂)))
        (hm₂ _ (((hN _).1 g1).resolve_left g4)))
  refine ⟨𝔘, ?_⟩
  convert h using 1
  funext j
  fin_cases j
  · simp [e1]
  · simp [e2]

/-- The order of a graph with a single vertex is flexible. -/
theorem isFlexible_of_single {D : OGraph V} {y : V} (hD : D.verts = {y}) : IsFlexible D := by
  have hmem : ∀ s : D.Port, s.1.1 = y := fun s => Finset.mem_singleton.1 (hD ▸ s.2)
  have hy : y ∈ D.verts := by simp [hD]
  have hsys : IsSystem D fun s => [s.1] := by
    refine ⟨fun s _ => IsArm.singleton s, fun a b hab => ?_, fun x hx => ?_⟩
    · have h := D.adj_mem hab
      rw [hD, Finset.mem_singleton, Finset.mem_singleton] at h
      exact absurd (h.1.trans h.2.symm) hab.ne
    · rw [← exTwo_port_iff (p := fun s => [s.1].getLast? = some x)]
      rw [hD, Finset.mem_singleton] at hx
      subst hx
      refine ⟨⟨(x, false), hy⟩, ⟨(x, true), hy⟩, by simp, fun s => ?_⟩
      have h1 := hmem s
      obtain ⟨⟨a, _ | _⟩, h⟩ := s <;> simp_all
  exact fun M => ⟨_, hsys, fun s t => Relation.ReflTransGen.single (Or.inl (by
    simp only [hmem]))⟩

end Eppdc.Branch
