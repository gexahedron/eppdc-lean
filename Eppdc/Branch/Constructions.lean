module

public import Eppdc.Branch.FlexibleUnit
public import Eppdc.Pair

/-!
# Further constructions of units

* `bareUnit`, `isFixedUnit_bare`: the bare double (Definition `branch:bare`).
* `systemUnit`, `isFullUnit_of_systems`: Lemma `branch:single` (Single units from orders of `v + D`).
* `strongFamily`, `isUnitSystem_strongFamily_iff`: the encoding of two-fold unit systems used in the
  trusted definition `StrongDouble`.
* `isFullUnit_of_strongDouble`: Lemma `lem:expose` (Exposing two arrivals).
-/

@[expose] public section

namespace Eppdc.Branch

open Eppdc SimpleGraph PerfMatching Joining

universe u

variable {V : Type u} {E : OGraph V} {v : V}

/-! ### The bare double -/

section Bare

variable {a b : V}

/-- The two families of Definition `branch:bare`: `F₁` carries `vba` and `F₂` carries `vab` for
`ε = false`, and conversely for `ε = true`. -/
def bareUnit (v a b : V) (ε : Bool) : Start V ⊕ Fin 2 → List V
  | Sum.inl s => if s.2 then [s.1] else [s.1, v]
  | Sum.inr i => if (i = 0) = (ε = false) then [v, b, a] else [v, a, b]

/-- `E` is the ordered graph `v, D`, where `D` is an edge `ab` with `a < b` and `v` is adjacent to
`a` and `b`. -/
structure IsBare (E : OGraph V) (v a b : V) : Prop where
  verts : ∀ u, u ∈ E.verts ↔ u = v ∨ u = a ∨ u = b
  adj_a : E.graph.Adj v a
  adj_b : E.graph.Adj v b
  adj_ab : E.graph.Adj a b
  first : IsFirst E v
  lt : E.rank a < E.rank b

namespace IsBare

variable (H : IsBare E v a b)
include H

theorem mem_a : a ∈ E.verts ∧ a ≠ v := ⟨(H.verts a).2 (by simp), H.adj_a.ne'⟩

theorem mem_b : b ∈ E.verts ∧ b ≠ v := ⟨(H.verts b).2 (by simp), H.adj_b.ne'⟩

/-- The six ports. -/
theorem port_cases (x : UPort E v 2) :
    x = Sum.inl ⟨(a, false), H.mem_a⟩ ∨ x = Sum.inl ⟨(a, true), H.mem_a⟩ ∨
    x = Sum.inl ⟨(b, false), H.mem_b⟩ ∨ x = Sum.inl ⟨(b, true), H.mem_b⟩ ∨
    x = Sum.inr 0 ∨ x = Sum.inr 1 := by
  rcases x with ⟨⟨u, ε⟩, h1, h2⟩ | i
  · rcases (H.verts u).1 h1 with rfl | rfl | rfl
    · exact absurd rfl h2
    · cases ε <;> simp
    · cases ε <;> simp
  · fin_cases i <;> simp

set_option linter.unusedSimpArgs false in
theorem isUnitSystem (ε : Bool) : IsUnitSystem E v 2 (bareUnit v a b ε) := by
  have hva := H.adj_a.ne
  have hvb := H.adj_b.ne
  have hab := H.adj_ab.ne
  -- two ports whose union of edges is known
  have two : ∀ (p : UPort E v 2 → Prop) (x y : UPort E v 2), x ≠ y → p x → p y →
      (∀ z, p z → z = x ∨ z = y) → Nat.card {z // p z} = 2 := fun p x y h1 h2 h3 h4 =>
    exTwo_iff_natCard.1 ⟨x, y, h1, fun z => ⟨h4 z, by rintro (rfl | rfl) <;> assumption⟩⟩
  have hedge : ∀ c d, (c = v ∧ d = a) ∨ (c = v ∧ d = b) ∨ (c = a ∧ d = b) →
      Nat.card {x : UPort E v 2 // UsesEdge (pathAt (bareUnit v a b ε) x) c d} = 2 := by
    rintro c d (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · refine two _ (Sum.inl ⟨(d, false), H.mem_a⟩) (Sum.inr (if ε then 0 else 1)) (by simp) ?_ ?_ ?_
      · simp [bareUnit]
      · cases ε <;> simp [bareUnit]
      · intro z
        rcases H.port_cases z with rfl | rfl | rfl | rfl | rfl | rfl <;> cases ε <;>
          simp [bareUnit, hva, hvb, hab, hab.symm, hva.symm, hvb.symm]
    · refine two _ (Sum.inl ⟨(d, false), H.mem_b⟩) (Sum.inr (if ε then 1 else 0)) (by simp) ?_ ?_ ?_
      · simp [bareUnit]
      · cases ε <;> simp [bareUnit]
      · intro z
        rcases H.port_cases z with rfl | rfl | rfl | rfl | rfl | rfl <;> cases ε <;>
          simp [bareUnit, hva, hvb, hab, hab.symm, hva.symm, hvb.symm]
    · refine two _ (Sum.inr 0) (Sum.inr 1) (by simp) ?_ ?_ ?_
      · cases ε <;> simp [bareUnit]
      · cases ε <;> simp [bareUnit]
      · intro z
        rcases H.port_cases z with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [bareUnit, hva, hvb, hab, hab.symm, hva.symm, hvb.symm]
  have hcomm : ∀ c d, Nat.card {x : UPort E v 2 // UsesEdge (pathAt (bareUnit v a b ε) x) c d} =
      Nat.card {x : UPort E v 2 // UsesEdge (pathAt (bareUnit v a b ε) x) d c} := fun c d =>
    Nat.card_congr (Equiv.subtypeEquivRight fun x => usesEdge_comm)
  refine ⟨fun i => ?_, fun i => ?_, fun s hs hsv => ?_, fun c d hcd => ?_, fun u hu huv => ?_, ?_⟩
  · by_cases h : (i = 0) = (ε = false)
    · simp only [bareUnit, ite_eq_left h]
      exact ⟨rfl, by simp [H.adj_b, H.adj_ab.symm], by simp [hva, hvb, hab.symm]⟩
    · simp only [bareUnit, ite_eq_right h]
      exact ⟨rfl, by simp [H.adj_a, H.adj_ab], by simp [hva, hvb, hab]⟩
  · simp only [bareUnit]; split_ifs <;> simp
  · obtain ⟨u, _ | _⟩ := s
    · refine isArm_pair.2 ⟨?_, signOK_false.2 (H.first.lt hs hsv)⟩
      rcases (H.verts u).1 hs with rfl | rfl | rfl
      · exact absurd rfl hsv
      · exact H.adj_a.symm
      · exact H.adj_b.symm
    · exact IsArm.singleton _
  · have h1 := (H.verts c).1 (E.adj_mem hcd).1
    have h2 := (H.verts d).1 (E.adj_mem hcd).2
    have h3 := hcd.ne
    have h4 : ((c = v ∧ d = a) ∨ (c = v ∧ d = b) ∨ (c = a ∧ d = b)) ∨
        ((d = v ∧ c = a) ∨ (d = v ∧ c = b) ∨ (d = a ∧ c = b)) := by
      rcases h1 with h | h | h <;> rcases h2 with g | g | g <;>
        first
          | exact absurd (h.trans g.symm) h3
          | tauto
    rcases h4 with h4 | h4
    · exact hedge _ _ h4
    · rw [hcomm]; exact hedge _ _ h4
  · rcases (H.verts u).1 hu with rfl | rfl | rfl
    · exact absurd rfl huv
    · refine two _ (Sum.inl ⟨(u, true), H.mem_a⟩) (Sum.inr (if ε then 1 else 0)) (by simp) ?_ ?_ ?_
      · simp [bareUnit]
      · cases ε <;> simp [bareUnit]
      · intro z
        rcases H.port_cases z with rfl | rfl | rfl | rfl | rfl | rfl <;> cases ε <;>
          simp [bareUnit, hva, hvb, hab, hab.symm, hva.symm, hvb.symm]
    · refine two _ (Sum.inl ⟨(u, true), H.mem_b⟩) (Sum.inr (if ε then 0 else 1)) (by simp) ?_ ?_ ?_
      · simp [bareUnit]
      · cases ε <;> simp [bareUnit]
      · intro z
        rcases H.port_cases z with rfl | rfl | rfl | rfl | rfl | rfl <;> cases ε <;>
          simp [bareUnit, hva, hvb, hab, hab.symm, hva.symm, hvb.symm]
  · refine two _ (Sum.inl ⟨(a, false), H.mem_a⟩) (Sum.inl ⟨(b, false), H.mem_b⟩) (by simp [hab])
      ?_ ?_ ?_
    · simp [bareUnit]
    · simp [bareUnit]
    · intro z
      rcases H.port_cases z with rfl | rfl | rfl | rfl | rfl | rfl <;> cases ε <;>
        simp [bareUnit, hva, hvb, hab, hab.symm, hva.symm, hvb.symm]

theorem isArrivals (ε : Bool) :
    IsArrivals E v (bareUnit v a b ε) ![(a, false), (b, false)] where
  inj := by
    have := H.adj_ab.ne
    intro i j
    fin_cases i <;> fin_cases j <;> simp [this, this.symm]
  iff s := by
    obtain ⟨u, _ | _⟩ := s
    · simp only [Fin.exists_fin_two, H.verts]
      have h1 := H.adj_a.ne'
      have h2 := H.adj_b.ne'
      constructor
      · rintro (h | h)
        · obtain rfl : a = u := (Prod.mk.inj h).1
          simp [bareUnit, h1]
        · obtain rfl : b = u := (Prod.mk.inj h).1
          simp [bareUnit, h2]
      · rintro ⟨rfl | rfl | rfl, h, -⟩
        · exact absurd rfl h
        · simp
        · simp
    · simp only [Fin.exists_fin_two]
      constructor
      · rintro (h | h) <;> simp at h
      · rintro ⟨-, h, h'⟩
        exact absurd (by simpa [bareUnit] using h') h

/-- **Definition `branch:bare` (Bare double).**  The bare double is a double unit with the fixed
arrivals `a⁻` and `b⁻`. -/
theorem isFixedUnit :
    IsFixedUnit E v 2 (Set.range (bareUnit v a b)) ![(a, false), (b, false)] where
  nonempty := ⟨_, false, rfl⟩
  isUnitSystem := by rintro _ ⟨ε, rfl⟩; exact H.isUnitSystem ε
  arrivals := by rintro _ ⟨ε, rfl⟩; exact H.isArrivals ε
  flexible := by
    classical
    have hab := H.adj_ab.ne
    let P := MainPort E v ![((a, false) : Start V), (b, false)]
    let xa : P := ⟨Sum.inl ⟨(a, true), H.mem_a⟩, fun i => by fin_cases i <;> simp⟩
    let xb : P := ⟨Sum.inl ⟨(b, true), H.mem_b⟩, fun i => by fin_cases i <;> simp⟩
    let x0 : P := ⟨Sum.inr 0, mainPort_departure _ _⟩
    let x1 : P := ⟨Sum.inr 1, mainPort_departure _ _⟩
    have hbij : Function.Bijective (![xa, xb, x0, x1] : Fin 4 → P) := by
      constructor
      · intro i j h
        have h := congrArg (fun z : P => z.1) h
        revert h
        fin_cases i <;> fin_cases j <;> simp [xa, xb, x0, x1, hab, hab.symm]
      · rintro ⟨x, hx⟩
        rcases H.port_cases x with rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd rfl (hx 0)
        · exact ⟨0, rfl⟩
        · exact absurd rfl (hx 1)
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
    let e := Equiv.ofBijective _ hbij
    let _ : Fintype P := Fintype.ofEquiv _ e
    have hcard : Fintype.card P = 4 := by rw [← Fintype.card_congr e]; rfl
    let A : Bool → PerfMatching P := fun ε => ((H.isUnitSystem ε).paired_main (H.isArrivals ε)).matching
    have hA : ∀ ε x, (pathAt (bareUnit v a b ε) ((A ε).mate x).1).getLast? =
        (pathAt (bareUnit v a b ε) x.1).getLast? := fun ε x =>
      ((H.isUnitSystem ε).paired_main (H.isArrivals ε)).apply_mate x
    have h0 : (A false).mate xa = x0 := (Paired.mate_eq_iff _).2 ⟨fun h => by
      simpa [xa, x0] using congrArg (fun z : P => z.1) h, by
      simp [xa, x0, bareUnit]⟩
    have h1 : (A true).mate xa = x1 := (Paired.mate_eq_iff _).2 ⟨fun h => by
      simpa [xa, x1] using congrArg (fun z : P => z.1) h, by
      simp [xa, x1, bareUnit]⟩
    refine flexible_of_card_four hcard (A := A false) (B := A true) ⟨_, ⟨false, rfl⟩, hA false⟩
      ⟨_, ⟨true, rfl⟩, hA true⟩ fun h => ?_
    rw [h, h1] at h0
    simpa [x0, x1] using congrArg (fun z : P => z.1) h0

end IsBare

end Bare

/-! ### Single units from systems -/

/-- The family of Lemma `branch:single`: the path at the departure is the arm at `v⁺`. -/
def systemUnit (v : V) (σ : Start V → List V) : Start V ⊕ Fin 1 → List V :=
  Sum.elim σ fun _ => σ (v, true)

section Single

/-- The ports of a single unit are the starts of `v, D`: `F` is `v⁺` and `E` is `v⁻`. -/
noncomputable def singlePort (hv : v ∈ E.verts) : FPort E v 1 ≃ E.Port :=
  Equiv.ofBijective (Sum.elim (Sum.elim (fun s => ⟨s.1, s.2.1⟩) fun _ => ⟨(v, true), hv⟩)
    fun _ => ⟨(v, false), hv⟩) (by
    constructor
    · rintro ((s | i) | i) ((t | j) | j) h
      · exact congrArg (Sum.inl ∘ Sum.inl) (Subtype.ext (congrArg (fun z : E.Port => z.1) h))
      · exact absurd (congrArg (fun z : E.Port => z.1.1) h) s.2.2
      · exact absurd (congrArg (fun z : E.Port => z.1.1) h) s.2.2
      · exact absurd (congrArg (fun z : E.Port => z.1.1) h).symm t.2.2
      · rw [Subsingleton.elim i j]
      · exact absurd (congrArg (fun z : E.Port => z.1.2) h) (by simp)
      · exact absurd (congrArg (fun z : E.Port => z.1.1) h).symm t.2.2
      · exact absurd (congrArg (fun z : E.Port => z.1.2) h) (by simp)
      · rw [Subsingleton.elim i j]
    · rintro ⟨⟨u, ε⟩, hu⟩
      by_cases h : u = v
      · subst h
        cases ε
        · exact ⟨Sum.inr 0, rfl⟩
        · exact ⟨Sum.inl (Sum.inr 0), rfl⟩
      · exact ⟨Sum.inl (Sum.inl ⟨(u, ε), hu, h⟩), rfl⟩)

variable (hv : v ∈ E.verts) {σ : Start V → List V}

@[simp] theorem singlePort_start (s) : (singlePort (E := E) hv (Sum.inl (Sum.inl s))).1 = s.1 := rfl

@[simp] theorem singlePort_dep (i) : (singlePort (E := E) hv (Sum.inl (Sum.inr i))).1 = (v, true) :=
  rfl

@[simp] theorem singlePort_arrival (i) : (singlePort (E := E) hv (Sum.inr i)).1 = (v, false) := rfl

theorem pathAt_systemUnit (x : UPort E v 1) :
    pathAt (systemUnit v σ) x = σ (singlePort (E := E) hv (Sum.inl x)).1 := by
  rcases x with s | i <;> rfl

variable [DecidableEq V]

/-- The arm at `v⁻` is trivial, because `v` is the smallest vertex. -/
theorem first_neg_arm (hv : IsFirst E v) (hσ : IsSystem E σ) : σ (v, false) = [v] :=
  arm_eq_singleton (hσ.arm (v, false) (by simpa using hv.1)) fun u hu h => by
    have := hv.2 u (E.adj_mem hu).2
    rw [signOK_false] at h; omega

variable (hf : IsFirst E v) (hσ : IsSystem E σ) (hne : σ (v, true) ≠ [v])

include hf hσ hne

/-- The start that is paired with `v⁻` in the terminal matching. -/
theorem exists_single_arrival : ∃ a : {s : Start V // s.1 ∈ E.verts ∧ s.1 ≠ v},
    hσ.terminalMatching.mate ⟨(v, false), hf.1⟩ = ⟨a.1, a.2.1⟩ := by
  obtain ⟨⟨⟨u, ε⟩, hu⟩, h⟩ : ∃ t, hσ.terminalMatching.mate ⟨(v, false), hf.1⟩ = t := ⟨_, rfl⟩
  by_cases huv : u = v
  · subst huv
    exfalso
    cases ε
    · exact mate_ne _ _ h
    · have h1 := hσ.getLast?_mate ⟨(u, false), hf.1⟩
      rw [h, first_neg_arm hf hσ] at h1
      have h2 := hσ.arm (u, true) (by simpa using hf.1)
      exact hne (eq_singleton_of_last h2.nodup h2.1 h1)
  · exact ⟨⟨(u, ε), hu, huv⟩, h⟩

theorem isUnitSystem_systemUnit : IsUnitSystem E v 1 (systemUnit v σ) := by
  have harm := hσ.arm (v, true) (by simpa using hf.1)
  have h0 := first_neg_arm hf hσ
  -- two starts different from `v⁻` are two ports
  have two : ∀ p : List V → Prop, ¬ p [v] → ExTwo (fun s : E.Port => p (σ s.1)) →
      Nat.card {x : UPort E v 1 // p (pathAt (systemUnit v σ) x)} = 2 := by
    intro p hp h
    rw [← exTwo_iff_natCard]
    refine h.of_map (fun s => ((singlePort hf.1).symm s).elim id fun _ => Sum.inr 0)
      (fun s hs => ?_) (fun x hx => ?_) fun s t hs ht e => ?_
    · obtain ⟨x, rfl⟩ := (singlePort hf.1).surjective s
      rcases x with x | i
      · simp only [Equiv.symm_apply_apply, Sum.elim_inl, id]
        rw [pathAt_systemUnit hf.1]; exact hs
      · exact absurd (h0 ▸ hs) hp
    · exact ⟨singlePort hf.1 (Sum.inl x), by
        rw [← pathAt_systemUnit (σ := σ) hf.1]; exact hx, by simp⟩
    · obtain ⟨x, rfl⟩ := (singlePort hf.1).surjective s
      obtain ⟨y, rfl⟩ := (singlePort hf.1).surjective t
      rcases x with x | i
      · rcases y with y | j
        · simp only [Equiv.symm_apply_apply, Sum.elim_inl, id] at e
          rw [e]
        · exact absurd (h0 ▸ ht) hp
      · exact absurd (h0 ▸ hs) hp
  refine ⟨fun _ => isPathFrom_of_isArm harm, fun _ => ?_, fun s hs _ => hσ.arm s (by simpa using hs),
    fun a b hab => two (fun w => UsesEdge w a b) (by simp)
      ((exTwo_port_iff (p := fun s => UsesEdge (σ s) a b)).2 (hσ.edge_twice a b hab)),
    fun u hu huv => two (fun w => w.getLast? = some u) (by simpa using huv.symm)
      ((exTwo_port_iff (p := fun s => (σ s).getLast? = some u)).2 (hσ.term_twice u hu)), ?_⟩
  · change 2 ≤ (σ (v, true)).length
    have h1 := harm.eq_cons
    cases ht : (σ (v, true)).tail with
    | nil => rw [ht] at h1; exact absurd h1 hne
    | cons b l => rw [h1, ht]; simp
  · obtain ⟨a, ha⟩ := exists_single_arrival hf hσ hne
    have hav : (σ a.1).getLast? = some v := by
      have := hσ.getLast?_mate ⟨(v, false), hf.1⟩
      rw [ha, h0] at this; exact this
    rw [Nat.card_eq_one_iff_exists]
    refine ⟨⟨Sum.inl a, hav⟩, fun ⟨x, hx⟩ => Subtype.ext ?_⟩
    rw [pathAt_systemUnit hf.1] at hx
    have h1 := (hσ.getLast?_eq_iff (s := ⟨(v, false), hf.1⟩) (t := singlePort hf.1 (Sum.inl x))).1
      (by rw [hx, h0]; rfl)
    rcases h1 with h1 | h1
    · have : singlePort hf.1 (Sum.inl x) = singlePort hf.1 (Sum.inr 0) := h1
      exact absurd ((singlePort hf.1).injective this) (by simp)
    · rw [ha] at h1
      have : singlePort hf.1 (Sum.inl x) = singlePort hf.1 (Sum.inl (Sum.inl a)) := h1
      exact Sum.inl_injective ((singlePort hf.1).injective this)

theorem isUnitMatching_systemUnit : ∃ arr, IsArrivals E v (systemUnit v σ) arr ∧
    IsUnitMatching (systemUnit v σ) arr (hσ.terminalMatching.map (singlePort hf.1).symm) := by
  have hU := isUnitSystem_systemUnit hf hσ hne
  obtain ⟨arr, harr⟩ := hU.exists_arrivals
  have h0 := first_neg_arm hf hσ
  have hmate : ∀ x y, (hσ.terminalMatching.map (singlePort hf.1).symm).mate x = y ↔
      hσ.terminalMatching.mate (singlePort hf.1 x) = singlePort hf.1 y := fun x y => by
    rw [map_mate, Equiv.symm_symm, Equiv.symm_apply_eq]
  refine ⟨arr, harr, fun i => ⟨harr.mem i, ?_⟩, fun x hx => ?_⟩
  · rw [hmate, hσ.mate_eq_iff]
    refine ⟨fun e => ?_, ?_⟩
    · exact absurd ((singlePort hf.1).injective e) (by simp)
    · rw [singlePort_start, singlePort_arrival, h0]; exact harr.last i
  · rcases h : (hσ.terminalMatching.map (singlePort hf.1).symm).mate (Sum.inl x) with y | i
    · refine ⟨y, rfl, ?_⟩
      rw [hmate] at h
      rw [pathAt_systemUnit hf.1, pathAt_systemUnit hf.1, ← h, hσ.getLast?_mate]
    · exfalso
      refine (hU.main_iff harr).1 hx ?_
      rw [hmate, hσ.mate_eq_iff, singlePort_arrival, h0] at h
      rw [pathAt_systemUnit hf.1, ← h.2]; rfl

omit hσ hne in
/-- **Lemma `branch:single` (Single units from orders of `v + D`).**  Let `v` be the smallest vertex
of `E = v, D`, and let `𝔖` be a flexible set of systems on `E` in which the arm at `v⁺` is
nontrivial.  The families `U_F = Σ_{v⁺}`, `U_s = Σ_s` form a fully linked single unit. -/
theorem isFullUnit_of_flexibleSet {𝔖 : Set (Start V → List V)} (h : FlexibleSet E 𝔖)
    (hne : ∀ σ ∈ 𝔖, σ (v, true) ≠ [v]) : IsFullUnit E v 1 (systemUnit v '' 𝔖) where
  nonempty := by
    obtain ⟨σ, hσ, -⟩ := h.2 E.flipMatching
    exact ⟨_, σ, hσ, rfl⟩
  isUnitSystem := by
    rintro _ ⟨σ, hσ, rfl⟩; exact isUnitSystem_systemUnit hf (h.1 σ hσ) (hne σ hσ)
  flexible := by
    refine Flexible.mono ?_ ((flexible_image_map (singlePort hf.1).symm).2
      ((flexibleSet_iff h.1).1 h))
    rintro _ ⟨_, ⟨σ, hσ, rfl⟩, rfl⟩
    exact ⟨_, ⟨σ, hσ, rfl⟩, isUnitMatching_systemUnit hf (h.1 σ hσ) (hne σ hσ)⟩

omit hσ hne in
/-- **Lemma `branch:single`**, for the set of all systems with a nontrivial arm at `v⁺`. -/
theorem isFullUnit_of_systems
    (h : FlexibleSet E {σ | IsSystem E σ ∧ σ (v, true) ≠ [v]}) :
    IsFullUnit E v 1 (systemUnit v '' {σ | IsSystem E σ ∧ σ (v, true) ≠ [v]}) :=
  isFullUnit_of_flexibleSet hf h fun _ hσ => hσ.2

end Single

/-! ### Strong double systems -/

/-- The two-fold family encoded by `σ` in the definition of `StrongDouble`: the paths at `F₁` and
`F₂` are the words at `(v, true)` and `(v, false)`. -/
def strongFamily (v : V) (σ : Start V → List V) : Start V ⊕ Fin 2 → List V :=
  Sum.elim σ fun i => σ (v, i = 0)

section Strong

/-- The ports of a two-fold unit system are the starts of `v, D`. -/
noncomputable def strongPort (hv : v ∈ E.verts) : UPort E v 2 ≃ E.Port :=
  Equiv.ofBijective (Sum.elim (fun s => ⟨s.1, s.2.1⟩) fun i => ⟨(v, i = 0), hv⟩) (by
    constructor
    · rintro (s | i) (t | j) h
      · exact congrArg Sum.inl (Subtype.ext (congrArg (fun z : E.Port => z.1) h))
      · exact absurd (congrArg (fun z : E.Port => z.1.1) h) s.2.2
      · exact absurd (congrArg (fun z : E.Port => z.1.1) h).symm t.2.2
      · have := congrArg (fun z : E.Port => z.1.2) h
        fin_cases i <;> fin_cases j <;> simp_all
    · rintro ⟨⟨u, ε⟩, hu⟩
      by_cases h : u = v
      · subst h
        cases ε
        · exact ⟨Sum.inr 1, rfl⟩
        · exact ⟨Sum.inr 0, rfl⟩
      · exact ⟨Sum.inl ⟨(u, ε), hu, h⟩, rfl⟩)

theorem pathAt_strongFamily (hv : v ∈ E.verts) {σ : Start V → List V} (x : UPort E v 2) :
    pathAt (strongFamily v σ) x = σ (strongPort (E := E) hv x).1 := by
  rcases x with s | i <;> rfl

variable [DecidableEq V] {σ : Start V → List V}

/-- The trusted definition `StrongDouble` speaks about the two-fold unit systems of
`branch:unit-system`: for the smallest vertex `v`, a family `σ` is a relaxed system with the free
start `(v, false)` and nontrivial paths at `v` if and only if `strongFamily v σ` is a two-fold unit
system. -/
theorem isUnitSystem_strongFamily_iff (hv : IsFirst E v) :
    IsUnitSystem E v 2 (strongFamily v σ) ↔ IsRelaxedSystem E {(v, false)} σ ∧
      2 ≤ (σ (v, true)).length ∧ 2 ≤ (σ (v, false)).length := by
  have hcard : ∀ (p : List V → Prop) [DecidablePred p],
      Nat.card {x : UPort E v 2 // p (pathAt (strongFamily v σ) x)} =
        (E.starts.filter fun s => p (σ s)).card := fun p _ => by
    rw [card_starts_filter]
    exact Nat.card_congr ((strongPort hv.1).subtypeEquiv fun x => by rw [pathAt_strongFamily hv.1])
  constructor
  · intro h
    refine ⟨⟨fun s hs hs' => ?_, fun s _ hs' => ?_, fun a b hab => ?_, fun u hu => ?_⟩,
      h.dep_length 0, h.dep_length 1⟩
    · by_cases hsv : s.1 = v
      · obtain ⟨u, _ | _⟩ := s
        · exact absurd (by rw [show u = v from hsv]; rfl) hs'
        · obtain rfl : u = v := hsv
          have h1 : IsPathFrom E u (σ (u, true)) := h.dep_path 0
          refine ⟨h1.1, h1.2.1, h1.2.2, fun w hw => signOK_true.2 (hv.lt ?_ fun e => ?_)⟩
          · exact h1.mem_verts hv.1 w (List.mem_of_mem_tail hw)
          · exact h1.notMem_tail (e ▸ hw)
      · exact h.arm s (by simpa using hs) hsv
    · obtain rfl : s = (v, false) := hs'
      exact h.dep_path 1
    · rw [← hcard fun w => UsesEdge w a b]; exact h.edge_twice a b hab
    · rw [← hcard fun w => w.getLast? = some u]
      by_cases huv : u = v
      · rw [huv]; exact h.term_center
      · exact h.term_twice u hu huv
  · rintro ⟨h, h1, h2⟩
    have hv' : ∀ b, ((v, b) : Start V) ∈ E.starts := fun b => by simpa using hv.1
    refine ⟨fun i => ?_, fun i => ?_, fun s hs hsv => ?_, fun a b hab => ?_, fun u hu _ => ?_, ?_⟩
    · fin_cases i
      · exact isPathFrom_of_isArm (h.arm (v, true) (hv' _) (by simp))
      · exact h.path (v, false) (hv' _) rfl
    · fin_cases i
      · exact h1
      · exact h2
    · exact h.arm s (by simpa using hs) fun e => hsv (congrArg Prod.fst e)
    · rw [hcard fun w => UsesEdge w a b]; exact h.edge_twice a b hab
    · rw [hcard fun w => w.getLast? = some u]; exact h.term_twice u hu
    · rw [hcard fun w => w.getLast? = some v]; exact h.term_twice v hv.1

theorem _root_.Eppdc.StrongDouble.first {𝔖 : Set (Start V → List V)} (h : StrongDouble E v 𝔖) :
    IsFirst E v := ⟨h.1, h.2.1⟩

/-- The members of a strong double system are two-fold unit systems. -/
theorem _root_.Eppdc.StrongDouble.isUnitSystem {𝔖 : Set (Start V → List V)}
    (h : StrongDouble E v 𝔖) (hσ : σ ∈ 𝔖) : IsUnitSystem E v 2 (strongFamily v σ) :=
  (isUnitSystem_strongFamily_iff h.first).2 ⟨h.2.2.1.1 σ hσ, h.2.2.2 σ hσ⟩

/-- **Lemma `lem:expose` (Exposing two arrivals).**  Every strong double system on `v, D` is a fully
linked double unit. -/
theorem isFullUnit_of_strongDouble {𝔖 : Set (Start V → List V)} (h : StrongDouble E v 𝔖) :
    IsFullUnit E v 2 (strongFamily v '' 𝔖) := by
  classical
  have hv := h.first
  have hP : ∀ σ ∈ 𝔖, Paired fun s : E.Port => (σ s.1).getLast? := fun σ hσ =>
    Pair.relaxed_paired (h.2.2.1.1 σ hσ)
  have hU : ∀ σ ∈ 𝔖, IsUnitSystem E v 2 (strongFamily v σ) := fun σ hσ => h.isUnitSystem hσ
  let 𝒜 : Set (PerfMatching E.Port) := {A | ∃ σ, ∃ hσ : σ ∈ 𝔖, A = (hP σ hσ).matching}
  have h𝒜 : Flexible 𝒜 := fun M => by
    obtain ⟨σ, hσ, hc⟩ := h.2.2.1.2 M
    exact ⟨_, ⟨σ, hσ, rfl⟩, (hP σ hσ).closes_iff.2 hc⟩
  -- the pair of arrivals
  have hex : ∀ A : PerfMatching E.Port, ∃ γ : E.Port, A ∈ 𝒜 → ∃ σ ∈ 𝔖,
      (∀ s, (σ (A.mate s).1).getLast? = (σ s.1).getLast?) ∧ (σ γ.1).getLast? = some v ∧
      ∀ s : E.Port, (σ s.1).getLast? = some v → s = γ ∨ s = A.mate γ := by
    intro A
    by_cases hA : A ∈ 𝒜
    · obtain ⟨σ, hσ, rfl⟩ := hA
      obtain ⟨arr, harr⟩ := (hU σ hσ).exists_arrivals
      refine ⟨⟨arr 0, (harr.mem 0).1⟩, fun _ => ⟨σ, hσ, (hP σ hσ).apply_mate, harr.last 0,
        fun s hs => ?_⟩⟩
      exact (hP σ hσ).eq_iff.1 (hs.trans (harr.last 0).symm)
    · exact ⟨⟨(v, true), hv.1⟩, fun h => absurd h hA⟩
  choose γ hγ using hex
  have hsplit := flexible_split h𝒜 γ
  let e : E.Port ⊕ Bool ≃ FPort E v 2 :=
    Equiv.sumCongr (strongPort hv.1).symm finTwoEquiv.symm
  refine ⟨?_, ?_, Flexible.mono ?_ ((flexible_image_map e).2 hsplit)⟩
  · obtain ⟨σ, hσ, -⟩ := h.2.2.1.2 E.flipMatching
    exact ⟨_, σ, hσ, rfl⟩
  · rintro _ ⟨σ, hσ, rfl⟩; exact hU σ hσ
  -- a matching that arises by splitting the pair of arrivals
  have key : ∀ (σ : Start V → List V) (A : PerfMatching E.Port) (α : E.Port), σ ∈ 𝔖 →
      (∀ s, (σ (A.mate s).1).getLast? = (σ s.1).getLast?) → (σ α.1).getLast? = some v →
      (∀ s : E.Port, (σ s.1).getLast? = some v → s = α ∨ s = A.mate α) →
      ∃ U ∈ strongFamily v '' 𝔖, ∃ arr, IsArrivals E v U arr ∧
        IsUnitMatching U arr ((splitPair A α).map e) := by
    intro σ A α hσ h1 h2 h3
    have h2' : (σ (A.mate α).1).getLast? = some v := by rw [h1, h2]
    -- the ports with paths ending at `v` are starts of `D`
    have hD : ∀ s : E.Port, (σ s.1).getLast? = some v → s.1.1 ≠ v := fun s hs hsv => by
      obtain ⟨arr, harr⟩ := (hU σ hσ).exists_arrivals
      obtain ⟨x, rfl⟩ := (strongPort hv.1).surjective s
      rw [← pathAt_strongFamily (σ := σ) hv.1] at hs
      obtain ⟨i, rfl⟩ := (hU σ hσ).eq_arrival harr hs
      exact (harr.mem i).2 hsv
    let α' : E.Port := A.mate α
    let arr : Fin 2 → Start V := ![α.1, α'.1]
    have hport : ∀ s : E.Port, ∀ hs : s.1.1 ≠ v, (strongPort hv.1).symm s = Sum.inl ⟨s.1, s.2, hs⟩ :=
      fun s hs => (strongPort hv.1).symm_apply_eq.2 rfl
    refine ⟨_, ⟨σ, hσ, rfl⟩, arr, ⟨?_, fun s => ?_⟩, fun i => ?_, fun x hx => ?_⟩
    · have hne : α.1 ≠ α'.1 := fun e => A.mate_ne α (Subtype.ext e).symm
      intro i j
      fin_cases i <;> fin_cases j <;> simp [arr, hne, hne.symm]
    · rw [Fin.exists_fin_two]
      constructor
      · rintro (rfl | rfl)
        · exact ⟨α.2, hD α h2, h2⟩
        · exact ⟨α'.2, hD α' h2', h2'⟩
      · rintro ⟨g1, g2, g3⟩
        exact (h3 ⟨s, g1⟩ g3).imp (fun e => (congrArg Subtype.val e).symm)
          fun e => (congrArg Subtype.val e).symm
    · fin_cases i
      · refine ⟨⟨α.2, hD α h2⟩, ?_⟩
        change ((splitPair A α).map e).mate (e (Sum.inr false)) = _
        rw [map_mate_apply, splitPair_false]
        exact congrArg Sum.inl (hport α (hD α h2))
      · refine ⟨⟨α'.2, hD α' h2'⟩, ?_⟩
        change ((splitPair A α).map e).mate (e (Sum.inr true)) = _
        rw [map_mate_apply, splitPair_true]
        exact congrArg Sum.inl (hport α' (hD α' h2'))
    · obtain ⟨s, rfl⟩ := (strongPort hv.1).symm.surjective x
      have hne : ∀ t : E.Port, (σ t.1).getLast? = some v → (∃ i, arr i = t.1) → s ≠ t := by
        rintro t ht ⟨i, hi⟩ rfl
        apply hx i
        rw [hport s (hD s ht), hi]; rfl
      have g1 := hne α h2 ⟨0, rfl⟩
      have g2 := hne α' h2' ⟨1, rfl⟩
      refine ⟨(strongPort hv.1).symm (A.mate s), ?_, ?_⟩
      · change ((splitPair A α).map e).mate (e (Sum.inl s)) = _
        rw [map_mate_apply, splitPair_of_ne g1 g2]; rfl
      · rw [pathAt_strongFamily hv.1, pathAt_strongFamily hv.1, Equiv.apply_symm_apply,
          Equiv.apply_symm_apply, h1]
  rintro _ ⟨_, ⟨A, hA, rfl | rfl⟩, rfl⟩
  · obtain ⟨σ, hσ, h1, h2, h3⟩ := hγ A hA
    exact key σ A (γ A) hσ h1 h2 h3
  · obtain ⟨σ, hσ, h1, h2, h3⟩ := hγ A hA
    exact key σ A (A.mate (γ A)) hσ h1 (by rw [h1, h2]) fun s hs => by
      rw [mate_mate]; exact (h3 s hs).symm

end Strong

end Eppdc.Branch
