module

public import Eppdc.Branch.Assemble
public import Eppdc.DenseStatements

/-!
# Unit systems and units (Section `s:units`)

The ordered graph `v, D` (or `D, v`) is one ordered graph `E` with a distinguished vertex `v`, the
smallest one for a unit on the right of `v` and the greatest one for a unit on the left of `v`.
The starts of `D` are the starts of `E` with origin different from `v`.

* A `k`-fold unit system is a map `U : Start V ⊕ Fin k → List V`; `U (Sum.inl s)` is the path at
  the start `s` of `D`, and `U (Sum.inr i)` is the path at the departure `F_i`.  The values at other
  starts are irrelevant.
* `UPort E v k`: the ports `𝕊(D) ∪ {F_1, …, F_k}`; `FPort E v k`: these ports together with the
  arrival ports `E_1, …, E_k`, which are `Sum.inr i`.
* `IsUnitSystem E v k U`: Definition `branch:unit-system`.
* `IsArrivals E v U arr`: `arr : Fin k → Start V` enumerates the arrivals of `U`; it is the inverse
  of the bijection `β` of the paper.
* `IsUnitMatching U arr A`: `A` is the matching `A(U, β)`.
* `IsFixedUnit`, `IsFullUnit`, `UnitOn`: Definition `branch:unit`.
-/

@[expose] public section

namespace Eppdc.Branch

open Eppdc SimpleGraph PerfMatching Joining

universe u

variable {V : Type u}

/-! ### Definitions -/

/-- The ports of a `k`-fold unit system on `v, D`: the starts of `D` and the departures
`F_i = Sum.inr i`. -/
abbrev UPort (E : OGraph V) (v : V) (k : ℕ) : Type u :=
  {s : Start V // s.1 ∈ E.verts ∧ s.1 ≠ v} ⊕ Fin k

/-- The ports of a unit: the starts of `D`, the departures `F_i = Sum.inl (Sum.inr i)` and the
arrival ports `E_i = Sum.inr i`. -/
abbrev FPort (E : OGraph V) (v : V) (k : ℕ) : Type u := UPort E v k ⊕ Fin k

/-- The path of the family `U` at a port. -/
def pathAt {E : OGraph V} {v : V} {k : ℕ} (U : Start V ⊕ Fin k → List V) (x : UPort E v k) :
    List V := U (Sum.map Subtype.val id x)

/-- **Definition `branch:unit-system` (Unit systems).**  A `k`-fold unit system on the ordered
graph `E = v, D` (or `D, v`): every path at a departure is a nontrivial path that starts at `v`,
the path at a start `s` of `D` is an arm at `s` in `E`, every edge lies on exactly two of the paths,
every vertex of `D` is the last vertex of exactly two of them, and `v` is the last vertex of
exactly `k` of them. -/
structure IsUnitSystem (E : OGraph V) (v : V) (k : ℕ) (U : Start V ⊕ Fin k → List V) : Prop where
  dep_path : ∀ i, IsPathFrom E v (U (Sum.inr i))
  dep_length : ∀ i, 2 ≤ (U (Sum.inr i)).length
  arm : ∀ s : Start V, s.1 ∈ E.verts → s.1 ≠ v → IsArm E s (U (Sum.inl s))
  edge_twice : ∀ a b, E.graph.Adj a b →
    Nat.card {x : UPort E v k // UsesEdge (pathAt U x) a b} = 2
  term_twice : ∀ u ∈ E.verts, u ≠ v →
    Nat.card {x : UPort E v k // (pathAt U x).getLast? = some u} = 2
  term_center : Nat.card {x : UPort E v k // (pathAt U x).getLast? = some v} = k

/-- `arr` enumerates the arrivals of `U`, that is, the starts of `D` whose paths end at `v`. -/
structure IsArrivals (E : OGraph V) (v : V) {k : ℕ} (U : Start V ⊕ Fin k → List V)
    (arr : Fin k → Start V) : Prop where
  inj : Function.Injective arr
  iff : ∀ s : Start V, (∃ i, arr i = s) ↔
    s.1 ∈ E.verts ∧ s.1 ≠ v ∧ (U (Sum.inl s)).getLast? = some v

/-- `A` is the matching `A(U, β)`, where `β` maps the arrival `arr i` to the arrival port `E_i`: it
pairs `E_i` with the arrival `arr i`, and it pairs two of the remaining starts and departures if
their paths end at the same vertex. -/
structure IsUnitMatching {E : OGraph V} {v : V} {k : ℕ} (U : Start V ⊕ Fin k → List V)
    (arr : Fin k → Start V) (A : PerfMatching (FPort E v k)) : Prop where
  arrival : ∀ i, ∃ h, A.mate (Sum.inr i) = Sum.inl (Sum.inl ⟨arr i, h⟩)
  other : ∀ x : UPort E v k, (∀ i, Sum.map Subtype.val id x ≠ Sum.inl (arr i)) →
    ∃ y : UPort E v k, A.mate (Sum.inl x) = Sum.inl y ∧
      (pathAt U y).getLast? = (pathAt U x).getLast?

/-- The main group of a unit with the fixed arrivals `arr`: the starts of `D` that are not arrivals,
and the departures. -/
abbrev MainPort (E : OGraph V) (v : V) {k : ℕ} (arr : Fin k → Start V) : Type u :=
  {x : UPort E v k // ∀ i, Sum.map Subtype.val id x ≠ Sum.inl (arr i)}

/-- **Definition `branch:unit` (i).**  The nonempty set `𝔘` of `k`-fold unit systems is a unit with
the fixed arrivals `arr`: the matchings of the main group that pair two ports if their paths in `U`
end at the same vertex, for `U ∈ 𝔘`, form a flexible set. -/
structure IsFixedUnit (E : OGraph V) (v : V) (k : ℕ) (𝔘 : Set (Start V ⊕ Fin k → List V))
    (arr : Fin k → Start V) : Prop where
  nonempty : 𝔘.Nonempty
  isUnitSystem : ∀ U ∈ 𝔘, IsUnitSystem E v k U
  arrivals : ∀ U ∈ 𝔘, IsArrivals E v U arr
  flexible : Flexible {A : PerfMatching (MainPort E v arr) | ∃ U ∈ 𝔘, ∀ x,
    (pathAt U (A.mate x).1).getLast? = (pathAt U x.1).getLast?}

/-- **Definition `branch:unit` (ii).**  The nonempty set `𝔘` of `k`-fold unit systems is a fully
linked unit: the matchings `A(U, β)`, for all `U ∈ 𝔘` and all `β`, form a flexible set. -/
structure IsFullUnit (E : OGraph V) (v : V) (k : ℕ) (𝔘 : Set (Start V ⊕ Fin k → List V)) :
    Prop where
  nonempty : 𝔘.Nonempty
  isUnitSystem : ∀ U ∈ 𝔘, IsUnitSystem E v k U
  flexible : Flexible {A : PerfMatching (FPort E v k) | ∃ U ∈ 𝔘, ∃ arr, IsArrivals E v U arr ∧
    IsUnitMatching U arr A}

/-- **Definition `branch:unit` (Units).**  A `k`-fold unit: a unit with fixed arrivals or a fully
linked unit.  It is single if `k = 1` and double if `k = 2`. -/
def UnitOn (E : OGraph V) (v : V) (k : ℕ) (𝔘 : Set (Start V ⊕ Fin k → List V)) : Prop :=
  (∃ arr, IsFixedUnit E v k 𝔘 arr) ∨ IsFullUnit E v k 𝔘

/-- `v` is the smallest vertex of `E`. -/
def IsFirst (E : OGraph V) (v : V) : Prop := v ∈ E.verts ∧ ∀ u ∈ E.verts, E.rank v ≤ E.rank u

/-- `v` is the greatest vertex of `E`. -/
def IsLast (E : OGraph V) (v : V) : Prop := v ∈ E.verts ∧ ∀ u ∈ E.verts, E.rank u ≤ E.rank v

/-! ### First properties -/

variable {E : OGraph V} {v : V} {k : ℕ} {U : Start V ⊕ Fin k → List V} {arr : Fin k → Start V}
  {𝔘 : Set (Start V ⊕ Fin k → List V)}

@[simp] theorem pathAt_inl (s : {s : Start V // s.1 ∈ E.verts ∧ s.1 ≠ v}) :
    pathAt (E := E) U (Sum.inl s) = U (Sum.inl s.1) := rfl

@[simp] theorem pathAt_inr (i : Fin k) : pathAt (E := E) (v := v) U (Sum.inr i) = U (Sum.inr i) := rfl

theorem UnitOn.nonempty (h : UnitOn E v k 𝔘) : 𝔘.Nonempty :=
  h.elim (fun ⟨_, h⟩ => h.nonempty) fun h => h.nonempty

theorem UnitOn.isUnitSystem (h : UnitOn E v k 𝔘) : ∀ U ∈ 𝔘, IsUnitSystem E v k U :=
  h.elim (fun ⟨_, h⟩ => h.isUnitSystem) fun h => h.isUnitSystem

theorem IsFirst.lt (h : IsFirst E v) {u : V} (hu : u ∈ E.verts) (hne : u ≠ v) :
    E.rank v < E.rank u := lt_of_le_of_ne (h.2 u hu) (rank_ne h.1 hu hne.symm)

theorem IsLast.lt (h : IsLast E v) {u : V} (hu : u ∈ E.verts) (hne : u ≠ v) :
    E.rank u < E.rank v := lt_of_le_of_ne (h.2 u hu) (rank_ne hu h.1 hne)

theorem IsArrivals.mem (h : IsArrivals E v U arr) (i : Fin k) :
    (arr i).1 ∈ E.verts ∧ (arr i).1 ≠ v := by
  have := (h.iff _).1 ⟨i, rfl⟩
  exact ⟨this.1, this.2.1⟩

theorem IsArrivals.last (h : IsArrivals E v U arr) (i : Fin k) :
    (U (Sum.inl (arr i))).getLast? = some v := ((h.iff _).1 ⟨i, rfl⟩).2.2

/-- The arrival `arr i` as a port. -/
def IsArrivals.port (h : IsArrivals E v U arr) (i : Fin k) : UPort E v k :=
  Sum.inl ⟨arr i, h.mem i⟩

/-- The arrivals of a unit on the right of `v` are negative starts. -/
theorem IsArrivals.neg (h : IsArrivals E v U arr) (hU : IsUnitSystem E v k U) (hv : IsFirst E v)
    (i : Fin k) : (arr i).2 = false := by
  have harm := hU.arm (arr i) (h.mem i).1 (h.mem i).2
  have h1 : v ∈ U (Sum.inl (arr i)) := List.mem_of_getLast? (h.last i)
  rw [harm.eq_cons] at h1
  have h2 := harm.sign v ((List.mem_cons.1 h1).resolve_left (h.mem i).2.symm)
  have h3 := hv.lt (h.mem i).1 (h.mem i).2
  rcases ha : arr i with ⟨a, _ | _⟩
  · rfl
  · rw [ha] at h2 h3
    rw [signOK_true] at h2
    exact absurd h2 (by simp only at h3; omega)

/-- The arrivals of a unit on the left of `v` are positive starts. -/
theorem IsArrivals.pos (h : IsArrivals E v U arr) (hU : IsUnitSystem E v k U) (hv : IsLast E v)
    (i : Fin k) : (arr i).2 = true := by
  have harm := hU.arm (arr i) (h.mem i).1 (h.mem i).2
  have h1 : v ∈ U (Sum.inl (arr i)) := List.mem_of_getLast? (h.last i)
  rw [harm.eq_cons] at h1
  have h2 := harm.sign v ((List.mem_cons.1 h1).resolve_left (h.mem i).2.symm)
  have h3 := hv.lt (h.mem i).1 (h.mem i).2
  rcases ha : arr i with ⟨a, _ | _⟩
  · rw [ha] at h2 h3
    rw [signOK_false] at h2
    exact absurd h2 (by simp only at h3; omega)
  · rfl

namespace IsUnitSystem

theorem dep_last_ne (hU : IsUnitSystem E v k U) (i : Fin k) :
    (U (Sum.inr i)).getLast? ≠ some v := (hU.dep_path i).last_ne (hU.dep_length i)

/-- The centre `v` is a vertex of `E` if there is a departure. -/
theorem center_mem (hU : IsUnitSystem E v k U) (i : Fin k) : v ∈ E.verts := by
  have h1 := (hU.dep_path i).eq_cons
  have h2 := hU.dep_length i
  have h3 := (hU.dep_path i).isChain
  cases ht : (U (Sum.inr i)).tail with
  | nil => rw [h1, ht] at h2; simp at h2
  | cons b l =>
    rw [h1, ht] at h3
    exact (E.adj_mem (List.isChain_cons_cons.1 h3).1).1

/-- The last vertex of a path of a unit system. -/
theorem exists_last (hU : IsUnitSystem E v k U) (x : UPort E v k) :
    ∃ u ∈ E.verts, (pathAt U x).getLast? = some u := by
  rcases x with s | i
  · exact (hU.arm s.1 s.2.1 s.2.2).exists_last s.2.1
  · have h1 := hU.dep_path i
    have h2 : U (Sum.inr i) ≠ [] := by rw [h1.eq_cons]; simp
    exact ⟨_, h1.mem_verts (hU.center_mem i) _ (List.getLast_mem h2),
      List.getLast?_eq_some_getLast h2⟩

/-- A port whose path ends at `v` is an arrival. -/
theorem eq_arrival (hU : IsUnitSystem E v k U) (ha : IsArrivals E v U arr) {x : UPort E v k}
    (h : (pathAt U x).getLast? = some v) : ∃ i, x = ha.port i := by
  rcases x with s | i
  · obtain ⟨i, hi⟩ := (ha.iff s.1).2 ⟨s.2.1, s.2.2, h⟩
    exact ⟨i, congrArg Sum.inl (Subtype.ext hi.symm)⟩
  · exact absurd h (hU.dep_last_ne i)

/-- The condition that a port is not an arrival, in terms of the last vertex of its path. -/
theorem main_iff (hU : IsUnitSystem E v k U) (ha : IsArrivals E v U arr) {x : UPort E v k} :
    (∀ i, Sum.map Subtype.val id x ≠ Sum.inl (arr i)) ↔ (pathAt U x).getLast? ≠ some v := by
  constructor
  · intro h e
    obtain ⟨i, rfl⟩ := hU.eq_arrival ha e
    exact h i rfl
  · intro h i e
    apply h
    change (U (Sum.map Subtype.val id x)).getLast? = _
    rw [e]; exact ha.last i

/-- Every unit system has an enumeration of its arrivals. -/
theorem exists_arrivals (hU : IsUnitSystem E v k U) : ∃ arr, IsArrivals E v U arr := by
  have hfin : Finite {s : Start V // s.1 ∈ E.verts ∧ s.1 ≠ v} :=
    Finite.of_injective (fun s => (⟨s.1, s.2.1⟩ : E.Port)) fun _ _ h =>
      Subtype.ext (congrArg (fun x : E.Port => x.1) h)
  let e := Finite.equivFinOfCardEq hU.term_center
  have hinl : ∀ x : {x : UPort E v k // (pathAt U x).getLast? = some v},
      ∃ s, x.1 = Sum.inl s := by
    rintro ⟨s | i, h⟩
    · exact ⟨s, rfl⟩
    · exact absurd h (hU.dep_last_ne i)
  choose f hf using hinl
  refine ⟨fun i => (f (e.symm i)).1, fun i j h => ?_, fun s => ⟨?_, fun ⟨h1, h2, h3⟩ => ?_⟩⟩
  · have h1 : f (e.symm i) = f (e.symm j) := Subtype.ext h
    have h2 : e.symm i = e.symm j := Subtype.ext (by rw [hf, hf, h1])
    exact e.symm.injective h2
  · rintro ⟨i, rfl⟩
    have h1 := (e.symm i).2
    rw [hf] at h1
    exact ⟨(f (e.symm i)).2.1, (f (e.symm i)).2.2, h1⟩
  · let x : {x : UPort E v k // (pathAt U x).getLast? = some v} := ⟨Sum.inl ⟨s, h1, h2⟩, h3⟩
    refine ⟨e x, ?_⟩
    simp only [Equiv.symm_apply_apply]
    exact (congrArg Subtype.val (Sum.inl_injective (hf x))).symm

/-- The paths of the main group form a paired family. -/
theorem paired_main (hU : IsUnitSystem E v k U) (ha : IsArrivals E v U arr) :
    Paired fun x : MainPort E v arr => (pathAt U x.1).getLast? := by
  intro x
  have hx := (hU.main_iff ha).1 x.2
  obtain ⟨u, hu, hl⟩ := hU.exists_last x.1
  have huv : u ≠ v := fun e => hx (by rw [hl, e])
  obtain ⟨a, b, hab, h⟩ := exTwo_iff_natCard.2 (hU.term_twice u hu huv)
  have hmain : ∀ y, (pathAt U y).getLast? = some u →
      ∀ i, Sum.map Subtype.val id y ≠ Sum.inl (arr i) := fun y hy => (hU.main_iff ha).2 (by
    rw [hy]; simpa using huv)
  have hA := (h a).2 (Or.inl rfl)
  have hB := (h b).2 (Or.inr rfl)
  rcases (h x.1).1 hl with e | e
  · refine ⟨⟨b, hmain b hB⟩, ⟨fun e' => hab ?_, hB.trans hl.symm⟩, fun y hy => ?_⟩
    · rw [← e, ← e']
    · rcases (h y.1).1 (hy.2.trans hl) with e' | e'
      · exact absurd (Subtype.ext (e'.trans e.symm)) hy.1
      · exact Subtype.ext e'
  · refine ⟨⟨a, hmain a hA⟩, ⟨fun e' => hab ?_, hA.trans hl.symm⟩, fun y hy => ?_⟩
    · rw [← e, ← e']
    · rcases (h y.1).1 (hy.2.trans hl) with e' | e'
      · exact Subtype.ext e'
      · exact absurd (Subtype.ext (e'.trans e.symm)) hy.1

end IsUnitSystem

theorem mainPort_departure (arr : Fin k → Start V) (i : Fin k) :
    ∀ j, Sum.map Subtype.val id (Sum.inr i : UPort E v k) ≠ Sum.inl (arr j) := by simp

/-- The matching `A(U, β)` in terms of a matching of the main group. -/
theorem exists_unitMatching (ha : ∀ i, (arr i).1 ∈ E.verts ∧ (arr i).1 ≠ v)
    (hinj : Function.Injective arr) (B : PerfMatching (MainPort E v arr)) :
    ∃ A : PerfMatching (FPort E v k),
      (∀ i, A.mate (Sum.inr i) = Sum.inl (Sum.inl ⟨arr i, ha i⟩)) ∧
      ∀ x : MainPort E v arr, A.mate (Sum.inl x.1) = Sum.inl (B.mate x).1 := by
  classical
  let f : FPort E v k → FPort E v k := Sum.elim
    (fun x => if h : ∃ i, Sum.map Subtype.val id x = Sum.inl (arr i) then Sum.inr h.choose
      else Sum.inl (B.mate ⟨x, fun i e => h ⟨i, e⟩⟩).1)
    fun i => Sum.inl (Sum.inl ⟨arr i, ha i⟩)
  have h1 : ∀ i, f (Sum.inl (Sum.inl ⟨arr i, ha i⟩)) = Sum.inr i := fun i => by
    have h : ∃ j, Sum.map Subtype.val id (Sum.inl ⟨arr i, ha i⟩ : UPort E v k) = Sum.inl (arr j) :=
      ⟨i, rfl⟩
    have h2 : h.choose = i := (hinj (Sum.inl_injective (β := Fin k) h.choose_spec)).symm
    exact (dite_eq_left h).trans (congrArg Sum.inr h2)
  have h2 : ∀ x : MainPort E v arr, f (Sum.inl x.1) = Sum.inl (B.mate x).1 := fun x =>
    dite_eq_right fun ⟨i, e⟩ => x.2 i e
  have h3 : ∀ z : FPort E v k, (∃ i, z = Sum.inr i) ∨ (∃ i, z = Sum.inl (Sum.inl ⟨arr i, ha i⟩)) ∨
      ∃ x : MainPort E v arr, z = Sum.inl x.1 := by
    rintro (x | i)
    · by_cases h : ∃ i, Sum.map Subtype.val id x = Sum.inl (arr i)
      · obtain ⟨i, hi⟩ := h
        rcases x with s | j
        · exact Or.inr (Or.inl ⟨i, congrArg (Sum.inl ∘ Sum.inl)
            (Subtype.ext (Sum.inl_injective hi))⟩)
        · cases hi
      · push Not at h
        exact Or.inr (Or.inr ⟨⟨x, h⟩, rfl⟩)
    · exact Or.inl ⟨i, rfl⟩
  refine ⟨⟨f, fun z => ?_, fun z => ?_⟩, fun i => rfl, h2⟩
  · rcases h3 z with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨x, rfl⟩
    · exact h1 i
    · rw [h1]; rfl
    · rw [h2, h2, mate_mate]
  · rcases h3 z with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨x, rfl⟩
    · simp [f]
    · rw [h1]; simp
    · rw [h2]
      exact fun e => B.mate_ne x (Subtype.ext (Sum.inl_injective e))

/-- Existence of the matching `A(U, β)`. -/
theorem IsUnitSystem.exists_matching (hU : IsUnitSystem E v k U) (ha : IsArrivals E v U arr) :
    ∃ A : PerfMatching (FPort E v k), IsUnitMatching U arr A := by
  obtain ⟨A, h1, h2⟩ := exists_unitMatching ha.mem ha.inj (hU.paired_main ha).matching
  exact ⟨A, fun i => ⟨_, h1 i⟩, fun x hx => ⟨_, h2 ⟨x, hx⟩,
    (hU.paired_main ha).apply_mate ⟨x, hx⟩⟩⟩

/-- The matching `A(U, β)` is determined by `U` and `β`. -/
theorem IsUnitMatching.unique (hU : IsUnitSystem E v k U) (ha : IsArrivals E v U arr)
    {A B : PerfMatching (FPort E v k)} (hA : IsUnitMatching U arr A) (hB : IsUnitMatching U arr B) :
    A = B := by
  have h1 : ∀ i, A.mate (Sum.inr i) = B.mate (Sum.inr i) := fun i => by
    obtain ⟨_, h1⟩ := hA.arrival i
    obtain ⟨_, h2⟩ := hB.arrival i
    rw [h1, h2]
  ext1 z
  rcases z with x | i
  · by_cases hx : ∀ i, Sum.map Subtype.val id x ≠ Sum.inl (arr i)
    · obtain ⟨y, h2, h3⟩ := hA.other x hx
      obtain ⟨y', h2', h3'⟩ := hB.other x hx
      have hv := (hU.main_iff ha).1 hx
      have key : ∀ (C : PerfMatching (FPort E v k)) (z : UPort E v k),
          C.mate (Sum.inl x) = Sum.inl z → (pathAt U z).getLast? = (pathAt U x).getLast? →
          ∃ h, (hU.paired_main ha).matching.mate ⟨x, hx⟩ = ⟨z, h⟩ := fun C z h h' =>
        ⟨(hU.main_iff ha).2 (h' ▸ hv), (Paired.mate_eq_iff _).2
          ⟨fun e => C.mate_ne (Sum.inl x) (by rw [h]; exact congrArg (fun w => Sum.inl w.1) e), h'⟩⟩
      obtain ⟨h4, h5⟩ := key A y h2 h3
      obtain ⟨h4', h5'⟩ := key B y' h2' h3'
      rw [h2, h2']
      exact congrArg (fun w : MainPort E v arr => Sum.inl w.1) (h5.symm.trans h5')
    · push Not at hx
      obtain ⟨i, hi⟩ := hx
      obtain ⟨h, h2⟩ := hA.arrival i
      have hx : x = Sum.inl ⟨arr i, h⟩ := by
        rcases x with s | j
        · exact congrArg Sum.inl (Subtype.ext (Sum.inl_injective hi))
        · cases hi
      rw [hx, ← h2, mate_mate, h1, mate_mate]
  · exact h1 i

/-! ### Isomorphisms of starts: changes of the rank function and reversal -/

/-- The ordered graphs `E` and `E'` have the same graph, and `ρ` maps the starts of `E` to starts of
`E'` with the same origin and the same arms. -/
structure StartIso (E E' : OGraph V) (ρ : Start V ≃ Start V) : Prop where
  graph_eq : E.graph = E'.graph
  verts_eq : E.verts = E'.verts
  fst : ∀ s, (ρ s).1 = s.1
  arm : ∀ s w, s.1 ∈ E.verts → IsArm E s w → IsArm E' (ρ s) w

theorem startIso_reverse (E : OGraph V) : StartIso E E.reverse flipStart :=
  ⟨rfl, rfl, fun _ => rfl, fun _ _ _ h => isArm_reverse.2 h⟩

theorem startIso_sameOrder {E E' : OGraph V} (h : E.SameOrder E') :
    StartIso E E' (Equiv.refl _) :=
  ⟨h.graph_eq, h.verts_eq, fun _ => rfl, fun _ _ _ hw => h.isArm_mp hw⟩

/-- The family `U` with renamed starts. -/
def renameUnit (ρ : Start V ≃ Start V) (U : Start V ⊕ Fin k → List V) : Start V ⊕ Fin k → List V :=
  U ∘ Sum.map ρ.symm id

@[simp] theorem renameUnit_inl (ρ : Start V ≃ Start V) (s : Start V) :
    renameUnit ρ U (Sum.inl s) = U (Sum.inl (ρ.symm s)) := rfl

@[simp] theorem renameUnit_inr (ρ : Start V ≃ Start V) (i : Fin k) :
    renameUnit ρ U (Sum.inr i) = U (Sum.inr i) := rfl

namespace StartIso

variable {E' : OGraph V} {ρ : Start V ≃ Start V}

theorem symm_fst (h : StartIso E E' ρ) (s : Start V) : (ρ.symm s).1 = s.1 := by
  rw [← h.fst, Equiv.apply_symm_apply]

/-- The bijection of the ports of unit systems. -/
def uport (h : StartIso E E' ρ) (v : V) (k : ℕ) : UPort E v k ≃ UPort E' v k :=
  Equiv.sumCongr (ρ.subtypeEquiv fun s => by rw [h.fst, h.verts_eq]) (Equiv.refl _)

/-- The bijection of the ports of units. -/
def fport (h : StartIso E E' ρ) (v : V) (k : ℕ) : FPort E v k ≃ FPort E' v k :=
  Equiv.sumCongr (h.uport v k) (Equiv.refl _)

theorem pathAt_uport (h : StartIso E E' ρ) (x : UPort E v k) :
    pathAt (renameUnit ρ U) (h.uport v k x) = pathAt U x := by
  rcases x with s | i
  · exact congrArg (fun s => U (Sum.inl s)) (ρ.symm_apply_apply s.1)
  · rfl

theorem isUnitSystem (h : StartIso E E' ρ) (hU : IsUnitSystem E v k U) :
    IsUnitSystem E' v k (renameUnit ρ U) where
  dep_path i := by
    obtain ⟨h1, h2, h3⟩ := hU.dep_path i
    exact ⟨h1, h.graph_eq ▸ h2, h3⟩
  dep_length i := hU.dep_length i
  arm s hs hsv := by
    have h1 : (ρ.symm s).1 ∈ E.verts := by rw [h.symm_fst, h.verts_eq]; exact hs
    have := h.arm (ρ.symm s) _ h1 (hU.arm (ρ.symm s) h1 (by rw [h.symm_fst]; exact hsv))
    rwa [Equiv.apply_symm_apply] at this
  edge_twice a b hab := by
    rw [← hU.edge_twice a b (h.graph_eq ▸ hab)]
    exact (Nat.card_congr ((h.uport v k).subtypeEquiv fun x => by rw [h.pathAt_uport])).symm
  term_twice u hu huv := by
    rw [← hU.term_twice u (h.verts_eq ▸ hu) huv]
    exact (Nat.card_congr ((h.uport v k).subtypeEquiv fun x => by rw [h.pathAt_uport])).symm
  term_center := by
    refine Eq.trans ?_ hU.term_center
    exact (Nat.card_congr ((h.uport v k).subtypeEquiv fun x => by rw [h.pathAt_uport])).symm

theorem isArrivals (h : StartIso E E' ρ) (ha : IsArrivals E v U arr) :
    IsArrivals E' v (renameUnit ρ U) (ρ ∘ arr) where
  inj := ρ.injective.comp ha.inj
  iff s := by
    have : (∃ i, (ρ ∘ arr) i = s) ↔ ∃ i, arr i = ρ.symm s := by
      simp only [Function.comp_apply, Equiv.eq_symm_apply]
    rw [this, ha.iff, h.symm_fst, h.verts_eq]; rfl

/-- The bijection of the main groups. -/
def mainPort (h : StartIso E E' ρ) (v : V) (arr : Fin k → Start V) :
    MainPort E v arr ≃ MainPort E' v (ρ ∘ arr) :=
  (h.uport v k).subtypeEquiv fun x => forall_congr' fun i => by
    rcases x with s | j
    · simp [uport]
    · simp [uport]

theorem isUnitMatching (h : StartIso E E' ρ) {A : PerfMatching (FPort E v k)}
    (hA : IsUnitMatching U arr A) :
    IsUnitMatching (renameUnit ρ U) (ρ ∘ arr) (A.map (h.fport v k)) where
  arrival i := by
    obtain ⟨h1, h2⟩ := hA.arrival i
    refine ⟨by simpa [h.fst, ← h.verts_eq] using h1, ?_⟩
    change (A.map (h.fport v k)).mate (h.fport v k (Sum.inr i)) = _
    rw [map_mate_apply, h2]; rfl
  other x hx := by
    obtain ⟨x, rfl⟩ := (h.uport v k).surjective x
    obtain ⟨y, h1, h2⟩ := hA.other x fun i e => hx i (by
      rcases x with s | j
      · simp only [uport, Equiv.sumCongr_apply, Sum.map_inl] at e ⊢
        exact congrArg (fun s => Sum.inl (ρ s)) (Sum.inl_injective e)
      · cases e)
    refine ⟨h.uport v k y, ?_, by rw [h.pathAt_uport, h.pathAt_uport, h2]⟩
    change (A.map (h.fport v k)).mate (h.fport v k (Sum.inl x)) = _
    rw [map_mate_apply, h1]; rfl

theorem isFixedUnit (h : StartIso E E' ρ) (hU : IsFixedUnit E v k 𝔘 arr) :
    IsFixedUnit E' v k (renameUnit ρ '' 𝔘) (ρ ∘ arr) where
  nonempty := hU.nonempty.image _
  isUnitSystem := by
    rintro _ ⟨U, hU', rfl⟩; exact h.isUnitSystem (hU.isUnitSystem U hU')
  arrivals := by
    rintro _ ⟨U, hU', rfl⟩; exact h.isArrivals (hU.arrivals U hU')
  flexible := by
    refine Flexible.mono ?_ ((flexible_image_map (h.mainPort v arr)).2 hU.flexible)
    rintro _ ⟨A, ⟨U, hU', hA⟩, rfl⟩
    refine ⟨_, ⟨U, hU', rfl⟩, fun x => ?_⟩
    obtain ⟨x, rfl⟩ := (h.mainPort v arr).surjective x
    rw [map_mate_apply]
    change (pathAt _ (h.uport v k _)).getLast? = (pathAt _ (h.uport v k _)).getLast?
    rw [h.pathAt_uport, h.pathAt_uport, hA]

theorem isFullUnit (h : StartIso E E' ρ) (hU : IsFullUnit E v k 𝔘) :
    IsFullUnit E' v k (renameUnit ρ '' 𝔘) where
  nonempty := hU.nonempty.image _
  isUnitSystem := by
    rintro _ ⟨U, hU', rfl⟩; exact h.isUnitSystem (hU.isUnitSystem U hU')
  flexible := by
    refine Flexible.mono ?_ ((flexible_image_map (h.fport v k)).2 hU.flexible)
    rintro _ ⟨A, ⟨U, hU', arr, h1, h2⟩, rfl⟩
    exact ⟨_, ⟨U, hU', rfl⟩, _, h.isArrivals h1, h.isUnitMatching h2⟩

theorem unitOn (h : StartIso E E' ρ) (hU : UnitOn E v k 𝔘) :
    UnitOn E' v k (renameUnit ρ '' 𝔘) :=
  hU.imp (fun ⟨_, h'⟩ => ⟨_, h.isFixedUnit h'⟩) h.isFullUnit

end StartIso

@[simp] theorem renameUnit_refl : renameUnit (Equiv.refl _) U = U := by
  funext x; rcases x with s | i <;> rfl

@[simp] theorem image_renameUnit_refl : renameUnit (Equiv.refl _) '' 𝔘 = 𝔘 := by
  simp [Set.image]

/-- The reversed family of a set of unit systems. -/
def reverseUnit (𝔘 : Set (Start V ⊕ Fin k → List V)) : Set (Start V ⊕ Fin k → List V) :=
  renameUnit flipStart '' 𝔘

/-- A unit on the right of `v` is turned into a unit on the left of `v` by reversing the order, and
conversely. -/
theorem UnitOn.reverse (h : UnitOn E v k 𝔘) : UnitOn E.reverse v k (reverseUnit 𝔘) :=
  (startIso_reverse E).unitOn h

theorem IsFullUnit.reverse (h : IsFullUnit E v k 𝔘) : IsFullUnit E.reverse v k (reverseUnit 𝔘) :=
  (startIso_reverse E).isFullUnit h

theorem IsFixedUnit.reverse (h : IsFixedUnit E v k 𝔘 arr) :
    IsFixedUnit E.reverse v k (reverseUnit 𝔘) (flipStart ∘ arr) :=
  (startIso_reverse E).isFixedUnit h

/-- A unit depends only on the order, not on the rank function. -/
theorem UnitOn.sameOrder {E' : OGraph V} (h : UnitOn E v k 𝔘) (hE : E.SameOrder E') :
    UnitOn E' v k 𝔘 := by
  simpa using (startIso_sameOrder hE).unitOn h

theorem IsFullUnit.sameOrder {E' : OGraph V} (h : IsFullUnit E v k 𝔘) (hE : E.SameOrder E') :
    IsFullUnit E' v k 𝔘 := by
  simpa using (startIso_sameOrder hE).isFullUnit h

theorem IsFixedUnit.sameOrder {E' : OGraph V} (h : IsFixedUnit E v k 𝔘 arr)
    (hE : E.SameOrder E') : IsFixedUnit E' v k 𝔘 arr := by
  simpa using (startIso_sameOrder hE).isFixedUnit h

/-! ### The groups of a unit -/

/-- The groups of a unit, as described after Definition `branch:unit`.  The main group is `none`; it
contains all departures, and all ports if the unit is fully linked.  For a unit with fixed arrivals
the pair of the `i`-th arrival and of the arrival port `E_i` is the group `some i`.  Every group
carries a flexible set of matchings, and every independent choice in the groups is a matching
`A(U, β)`. -/
theorem UnitOn.exists_groups (h : UnitOn E v k 𝔘) :
    ∃ (g : FPort E v k → Option (Fin k)) (𝒜 : ∀ o, Set (PerfMatching {x // g x = o})),
      (∀ o, Flexible (𝒜 o)) ∧ (∀ o, (𝒜 o).Nonempty) ∧
      (∀ i, g (Sum.inl (Sum.inr i)) = none) ∧
      (∀ x, g x = none ∨ ∃ i, g x = g (Sum.inr i)) ∧
      (IsFullUnit E v k 𝔘 → ∀ x, g x = none) ∧
      ∀ B : ∀ o, PerfMatching {x // g x = o}, (∀ o, B o ∈ 𝒜 o) →
        ∃ U ∈ 𝔘, ∃ arr, IsArrivals E v U arr ∧
          IsUnitMatching U arr ((sigma B).map (Equiv.sigmaFiberEquiv g)) := by
  classical
  by_cases hfull : IsFullUnit E v k 𝔘
  · let g : FPort E v k → Option (Fin k) := fun _ => none
    let e : {x // g x = none} ≃ FPort E v k := Equiv.subtypeUnivEquiv fun _ => rfl
    let 𝒜₀ := {A : PerfMatching (FPort E v k) | ∃ U ∈ 𝔘, ∃ arr, IsArrivals E v U arr ∧
      IsUnitMatching U arr A}
    refine ⟨g, fun o => match o with
      | none => {A | A.map e ∈ 𝒜₀}
      | some _ => Set.univ, ?_, ?_, fun _ => rfl, fun _ => Or.inl rfl, fun _ _ => rfl, ?_⟩
    · rintro (_ | i)
      · exact (flexible_preimage_map e).2 hfull.flexible
      · intro M
        exact ⟨M, trivial, fun x => absurd x.2 (by simp [g])⟩
    · rintro (_ | i)
      · obtain ⟨U, hU⟩ := hfull.nonempty
        obtain ⟨arr, ha⟩ := (hfull.isUnitSystem U hU).exists_arrivals
        obtain ⟨A, hA⟩ := (hfull.isUnitSystem U hU).exists_matching ha
        exact ⟨A.map e.symm, by
          change (A.map e.symm).map e ∈ 𝒜₀
          rw [map_map_symm]; exact ⟨U, hU, arr, ha, hA⟩⟩
      · exact ⟨⟨id, fun _ => rfl, fun x => absurd x.2 (by simp [g])⟩, trivial⟩
    · intro B hB
      obtain ⟨U, hU, arr, ha, hA⟩ : (B none).map e ∈ 𝒜₀ := hB none
      refine ⟨U, hU, arr, ha, ?_⟩
      convert hA using 1
      refine map_eq_of_comm _ ?_
      rintro ⟨_ | i, x⟩
      · exact map_mate_apply e (B none) x
      · exact absurd x.2 (by simp [g])
  · obtain ⟨arr, hfix⟩ := h.resolve_right hfull
    obtain ⟨U₀, hU₀⟩ := hfix.nonempty
    have ha₀ := hfix.arrivals U₀ hU₀
    let isA : UPort E v k → Prop := fun x => ∃ i, Sum.map Subtype.val id x = Sum.inl (arr i)
    let g : FPort E v k → Option (Fin k) := Sum.elim
      (fun x => if h : isA x then some h.choose else none) some
    have g1 : ∀ i, g (Sum.inl (ha₀.port i)) = some i := fun i => by
      have h : isA (ha₀.port i) := ⟨i, rfl⟩
      have h2 : h.choose = i := (ha₀.inj (Sum.inl_injective (β := Fin k) h.choose_spec)).symm
      exact (dite_eq_left h).trans (congrArg some h2)
    have g2 : ∀ x, g x = none ↔ ∃ y : MainPort E v arr, x = Sum.inl y.1 := by
      rintro (x | i)
      · by_cases h : isA x
        · have h1 : g (Sum.inl x) = some h.choose := dite_eq_left h
          rw [h1]
          refine iff_of_false (by simp) ?_
          rintro ⟨y, hy⟩
          obtain ⟨i, hi⟩ := h
          exact y.2 i (by rw [← hi, Sum.inl_injective hy])
        · refine iff_of_true (dite_eq_right h) ⟨⟨x, fun i e => h ⟨i, e⟩⟩, rfl⟩
      · simp [g]
    have g3 : ∀ x i, g x = some i → x = Sum.inr i ∨ x = Sum.inl (ha₀.port i) := by
      rintro (x | j) i h
      · by_cases h' : isA x
        · obtain ⟨j, hj⟩ := h'
          have hx : x = ha₀.port j := by
            rcases x with s | j'
            · exact congrArg Sum.inl (Subtype.ext (Sum.inl_injective hj))
            · cases hj
          rw [hx, g1] at h
          right; rw [hx, Option.some_injective _ h]
        · have : g (Sum.inl x) = none := dite_eq_right h'
          rw [this] at h; cases h
      · left; rw [Option.some_injective _ h]
    let e : {x // g x = none} ≃ MainPort E v arr :=
      (Equiv.ofBijective (fun y : MainPort E v arr => (⟨Sum.inl y.1, (g2 _).2 ⟨y, rfl⟩⟩ :
        {x // g x = none})) ⟨fun y y' h => Subtype.ext (Sum.inl_injective
          (congrArg Subtype.val h)), fun x => by
            obtain ⟨y, hy⟩ := (g2 x.1).1 x.2
            exact ⟨y, Subtype.ext hy.symm⟩⟩).symm
    have he : ∀ y, e.symm y = ⟨Sum.inl y.1, (g2 _).2 ⟨y, rfl⟩⟩ := fun y => rfl
    let 𝒜₀ := {A : PerfMatching (MainPort E v arr) | ∃ U ∈ 𝔘, ∀ x,
      (pathAt U (A.mate x).1).getLast? = (pathAt U x.1).getLast?}
    -- the pair of an arrival and of its arrival port
    have hfinP : ∀ i, Finite {x // g x = some i} := fun i => by
      have : Set.Finite {x | g x = some i} := (Set.toFinite {Sum.inr i, Sum.inl (ha₀.port i)}).subset
        fun x hx => g3 x i hx
      exact this
    have hpair : ∀ i, Nonempty (PerfMatching {x // g x = some i}) := fun i =>
      @nonempty_of_even_natCard _ (hfinP i) (by
        have : Nat.card {x // g x = some i} = 2 := exTwo_iff_natCard.1
          ⟨Sum.inr i, Sum.inl (ha₀.port i), by simp, fun x => ⟨g3 x i, by
            rintro (rfl | rfl)
            · rfl
            · exact g1 i⟩⟩
        rw [this]; exact even_two)
    refine ⟨g, fun o => match o with
      | none => {A | A.map e ∈ 𝒜₀}
      | some _ => Set.univ, ?_, ?_, fun i => (g2 _).2 ⟨⟨Sum.inr i, by simp⟩, rfl⟩, ?_,
        fun h => absurd h hfull, ?_⟩
    · rintro (_ | i)
      · exact (flexible_preimage_map e).2 hfix.flexible
      · exact @flexible_univ _ (hfinP i)
    · rintro (_ | i)
      · refine ⟨((hfix.isUnitSystem U₀ hU₀).paired_main ha₀).matching.map e.symm, ?_⟩
        change (PerfMatching.map _ _).map e ∈ 𝒜₀
        rw [map_map_symm]
        exact ⟨U₀, hU₀, fun x => ((hfix.isUnitSystem U₀ hU₀).paired_main ha₀).apply_mate x⟩
      · exact ⟨(hpair i).some, trivial⟩
    · intro x
      rcases h : g x with _ | i
      · exact Or.inl rfl
      · exact Or.inr ⟨i, rfl⟩
    · intro B hB
      obtain ⟨U, hU, hA⟩ : (B none).map e ∈ 𝒜₀ := hB none
      refine ⟨U, hU, arr, hfix.arrivals U hU, fun i => ⟨ha₀.mem i, ?_⟩, fun x hx => ?_⟩
      · change ((sigma B).map (Equiv.sigmaFiberEquiv g)).mate
          (Equiv.sigmaFiberEquiv g ⟨some i, ⟨Sum.inr i, rfl⟩⟩) = _
        rw [map_mate_apply]
        change ((B (some i)).mate ⟨Sum.inr i, rfl⟩).1 = _
        refine (g3 _ i ((B (some i)).mate _).2).resolve_left fun e => ?_
        exact (B (some i)).mate_ne ⟨Sum.inr i, rfl⟩ (Subtype.ext e)
      · let y := ((B none).map e).mate ⟨x, hx⟩
        refine ⟨y.1, ?_, hA ⟨x, hx⟩⟩
        have hx' : g (Sum.inl x) = none := (g2 _).2 ⟨⟨x, hx⟩, rfl⟩
        change ((sigma B).map (Equiv.sigmaFiberEquiv g)).mate
          (Equiv.sigmaFiberEquiv g ⟨none, ⟨Sum.inl x, hx'⟩⟩) = _
        rw [map_mate_apply]
        change ((B none).mate ⟨Sum.inl x, hx'⟩).1 = _
        have h1 : e.symm y = (B none).mate (e.symm ⟨x, hx⟩) := by
          simp only [y, map_mate, Equiv.symm_apply_apply]
        have h2 := congrArg Subtype.val h1
        rw [he, he] at h2
        exact h2.symm

end Eppdc.Branch
