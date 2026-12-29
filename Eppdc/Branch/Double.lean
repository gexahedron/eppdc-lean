module

public import Eppdc.Branch.Bridge

/-!
# Replacing the greatest leaf by a fully linked double unit

This is part (iii) of `lem:glue`.  The two arrivals are continued by the arms at `v⁺` and `I_w` of a
system on `B_w`, and the paths at the two departures continue the arm at `q` and the trivial path at
`v⁺`.
-/

@[expose] public section

namespace Eppdc.Branch

open Eppdc SimpleGraph PerfMatching Joining

universe u

variable {V : Type u} [DecidableEq V] {E K : OGraph V} {v w : V} {B D : Finset V}

/-- A host with one exit gives a host with two exits, if the arm at a further start `p` at `v` may be
moved to an arrival: the path at `p` becomes the trivial path, which is continued in `D`, and the arm
at `p` continues an arrival. -/
theorem IsHost.expose {ε : Bool} {first : Start V → List V} {q : Start V} {y : List V}
    (H : IsHost E v B D 1 ε first (fun _ => q) fun _ => y) (hv : v ∈ B) {b : Bool}
    (hq : (v, b) ≠ q) (hs : ∀ d ∈ D, SignOK E (v, b) d)
    (hs' : ∀ s : Start V, s.1 ∈ D → s.2 = ε → ∀ z ∈ (first (v, b)).tail, SignOK E s z) :
    IsHost E v B D 2 ε (fun s => if s = (v, b) then [v] else first s) ![(v, b), q]
      ![first (v, b), y] := by
  have hp := H.arm (v, b) hv
  let first' : Start V → List V := fun s => if s = (v, b) then [v] else first s
  have f1 : first' (v, b) = [v] := ite_eq_left rfl
  have f2 : ∀ {s}, s ≠ (v, b) → first' s = first s := fun h => ite_eq_right h
  let P : {s : Start V // s.1 ∈ B} ⊕ Fin 1 → List V := Sum.elim (fun s => first s.1) fun _ => y
  let P' : {s : Start V // s.1 ∈ B} ⊕ Fin 2 → List V :=
    Sum.elim (fun s => first' s.1) ![first (v, b), y]
  let i : {s : Start V // s.1 ∈ B} ⊕ Fin 1 → {s : Start V // s.1 ∈ B} ⊕ Fin 2 :=
    Sum.elim (fun s => if s.1 = (v, b) then Sum.inr 0 else Sum.inl s) fun _ => Sum.inr 1
  have i1 : i (Sum.inl ⟨(v, b), hv⟩) = Sum.inr 0 := ite_eq_left rfl
  have i2 : ∀ {s : {s : Start V // s.1 ∈ B}}, s.1 ≠ (v, b) → i (Sum.inl s) = Sum.inl s :=
    fun h => ite_eq_right h
  have hP : ∀ t, P' (i t) = P t := by
    rintro (s | j)
    · by_cases hs : s.1 = (v, b)
      · obtain rfl : s = ⟨(v, b), hv⟩ := Subtype.ext hs
        rw [i1]; rfl
      · rw [i2 hs]; exact f2 hs
    · rfl
  have hinj : Function.Injective i := by
    rintro (s | j) (s' | j') h
    · by_cases h1 : s.1 = (v, b) <;> by_cases h2 : s'.1 = (v, b)
      · exact congrArg Sum.inl (Subtype.ext (h1.trans h2.symm))
      · obtain rfl : s = ⟨(v, b), hv⟩ := Subtype.ext h1
        rw [i1, i2 h2] at h; cases h
      · obtain rfl : s' = ⟨(v, b), hv⟩ := Subtype.ext h2
        rw [i1, i2 h1] at h; cases h
      · rw [i2 h1, i2 h2] at h
        rw [Sum.inl_injective h]
    · by_cases h1 : s.1 = (v, b)
      · obtain rfl : s = ⟨(v, b), hv⟩ := Subtype.ext h1
        rw [i1] at h
        exact absurd (Sum.inr_injective h) (by simp)
      · rw [i2 h1] at h; cases h
    · by_cases h1 : s'.1 = (v, b)
      · obtain rfl : s' = ⟨(v, b), hv⟩ := Subtype.ext h1
        rw [i1] at h
        exact absurd (Sum.inr_injective h) (by simp)
      · rw [i2 h1] at h; cases h
    · rw [Subsingleton.elim j j']
  have hsurj : ∀ t, (∃ t', i t' = t) ∨ t = Sum.inl ⟨(v, b), hv⟩ := by
    rintro (s | j)
    · by_cases h1 : s.1 = (v, b)
      · exact Or.inr (congrArg Sum.inl (Subtype.ext h1))
      · exact Or.inl ⟨Sum.inl s, i2 h1⟩
    · fin_cases j
      · exact Or.inl ⟨_, i1⟩
      · exact Or.inl ⟨Sum.inr 0, rfl⟩
  have hown : ∀ j, ((![(v, b), q] : Fin 2 → Start V) j).1 ∈ B := by
    intro j; fin_cases j
    · exact hv
    · exact H.own_mem 0
  refine ⟨?_, hown, fun s hs => ?_, fun s hs => ?_, fun j => ?_, fun j => ?_, fun j => ?_,
    fun j => ?_, fun s h1 h2 j => ?_, fun a ha c hc hac => ?_, fun x hx => ?_⟩
  · intro j j'
    fin_cases j <;> fin_cases j' <;> simp [hq, hq.symm]
  · by_cases h : s = (v, b)
    · rw [ite_eq_left h, h]; exact IsArm.singleton _
    · rw [ite_eq_right h]; exact H.arm s hs
  · by_cases h : s = (v, b)
    · rw [ite_eq_left h]; simpa using hv
    · rw [ite_eq_right h]; exact H.arm_mem s hs
  · fin_cases j
    · exact congrArg List.getLast? f1
    · exact (congrArg List.getLast? (f2 hq.symm)).trans (H.own_last 0)
  · fin_cases j
    · exact isPathFrom_of_isArm hp
    · exact H.ent_path 0
  · fin_cases j
    · exact H.arm_mem _ hv
    · exact H.ent_mem 0
  · fin_cases j
    · exact hs
    · exact H.own_sign 0
  · fin_cases j
    · exact hs' s h1 h2
    · exact H.ent_sign s h1 h2 0
  · refine (H.edge a ha c hc hac).of_map i (fun t ht => ?_) (fun t ht => ?_) fun t t' _ _ e => hinj e
    · change UsesEdge (P' (i t)) a c
      rw [hP]; exact ht
    · rcases hsurj t with ⟨t', rfl⟩ | rfl
      · refine ⟨t', ?_, rfl⟩
        change UsesEdge (P' (i t')) a c at ht
        rwa [hP] at ht
      · change UsesEdge (first' (v, b)) a c at ht
        rw [f1] at ht; simp at ht
  · refine (H.term x hx).of_map i (fun t ht => ⟨?_, ?_⟩) (fun t ht => ?_) fun t t' _ _ e => hinj e
    · change (P' (i t)).getLast? = some x
      rw [hP]; exact ht.1
    · intro j hj
      rcases t with s | l
      · by_cases h1 : s.1 = (v, b)
        · obtain rfl : s = ⟨(v, b), hv⟩ := Subtype.ext h1
          rw [i1] at hj; cases hj
        · rw [i2 h1] at hj
          have hj := congrArg Subtype.val (Sum.inl_injective hj)
          fin_cases j
          · exact h1 hj
          · exact ht.2 0 (congrArg Sum.inl (Subtype.ext hj))
      · cases hj
    · rcases hsurj t with ⟨t', rfl⟩ | rfl
      · refine ⟨t', ⟨?_, fun j hj => ?_⟩, rfl⟩
        · have h1 : (P' (i t')).getLast? = some x := ht.1
          rwa [hP] at h1
        · refine ht.2 1 ?_
          rw [hj]
          exact i2 hq.symm
      · exact absurd rfl (ht.2 0)

section Ports

variable (G : IsUnion E v B D) (L : IsLeafExt E K v w B D)

/-- The start `v⁺` of `B_w`. -/
def IsLeafExt.portN : K.Port := ⟨(v, true), L.leaf.mem_nbr⟩

/-- The ends of the three artificial links `O_w — F₂`, `v⁺ — E₁`, `I_w — E₂`. -/
def doubleEnd : Fin 3 × Bool → K.Port ⊕ FPort G.part v 2
  | (0, false) => Sum.inl ⟨outward K v w, L.leaf.mem⟩
  | (1, false) => Sum.inl L.portN
  | (2, false) => Sum.inl ⟨inward K v w, L.leaf.mem⟩
  | (0, true) => Sum.inr (Sum.inl (Sum.inr 1))
  | (1, true) => Sum.inr (Sum.inr 0)
  | (2, true) => Sum.inr (Sum.inr 1)

/-- The port of `B_w` or of the unit that belongs to a start of the union; the start `v⁺` of the union
is the departure `F₁`. -/
def doubleStart (s : E.Port) : K.Port ⊕ FPort G.part v 2 :=
  if h : s.1.1 ∈ D then Sum.inr (Sum.inl (G.portD 2 s.1 h)) else
    if s.1 = (v, true) then Sum.inr (Sum.inl (Sum.inr 0)) else
      Sum.inl (L.portB s.1 (((G.verts _).1 s.2).resolve_right h))

theorem doubleStart_D (s : E.Port) (h : s.1.1 ∈ D) :
    doubleStart G L s = Sum.inr (Sum.inl (G.portD 2 s.1 h)) := dite_eq_left h

theorem doubleStart_p (s : E.Port) (h : s.1 = (v, true)) :
    doubleStart G L s = Sum.inr (Sum.inl (Sum.inr 0)) := by
  have h' : s.1.1 ∉ D := by rw [h]; exact G.disj v G.mem
  exact (dite_eq_right h').trans (ite_eq_left h)

theorem doubleStart_B (s : E.Port) (h : s.1.1 ∈ B) (h' : s.1 ≠ (v, true)) :
    doubleStart G L s = Sum.inl (L.portB s.1 h) :=
  (dite_eq_right (G.disj _ h)).trans (ite_eq_right h')

/-- A name for every port of `B_w` and of the unit. -/
def doubleName : K.Port ⊕ FPort G.part v 2 → Start V × ℕ :=
  Sum.elim (fun s => (s.1, 0)) (Sum.elim (Sum.elim (fun s => (s.1, 1)) fun i => ((v, true), 2 + i.1))
    fun i => ((v, true), 4 + i.1))

/-- The number in the name of an end of an artificial link. -/
def doubleTag : Fin 3 × Bool → ℕ
  | (_, false) => 0
  | (i, true) => 3 + i.1

theorem doubleName_end (x : Fin 3 × Bool) : (doubleName G (doubleEnd G L x)).2 = doubleTag x := by
  obtain ⟨x, b⟩ := x
  fin_cases x <;> cases b <;> rfl

theorem double_injective : Function.Injective (Sum.elim (doubleStart G L) (doubleEnd G L)) := by
  have hvw : v ≠ w := L.leaf.ne
  have hio := outward_ne_inward (K := K) (v := v) (w := w)
  have tri : ∀ s : E.Port, (doubleName G (doubleStart G L s) = (s.1, 1)) ∨
      (s.1 = (v, true) ∧ doubleName G (doubleStart G L s) = ((v, true), 2)) ∨
      (s.1.1 ≠ w ∧ s.1 ≠ (v, true) ∧ doubleName G (doubleStart G L s) = (s.1, 0)) := fun s => by
    rcases (G.verts _).1 s.2 with h | h
    · by_cases h1 : s.1 = (v, true)
      · exact Or.inr (Or.inl ⟨h1, by rw [doubleStart_p G L s h1]; rfl⟩)
      · exact Or.inr (Or.inr ⟨fun e => L.notMem (e ▸ h), h1, by rw [doubleStart_B G L s h h1]; rfl⟩)
    · exact Or.inl (by rw [doubleStart_D G L s h]; rfl)
  have lk : ∀ x, (∃ n, 3 ≤ n ∧ doubleName G (doubleEnd G L x) = ((v, true), n)) ∨
      doubleName G (doubleEnd G L x) = ((v, true), 0) ∨
      ∃ b, doubleName G (doubleEnd G L x) = ((w, b), 0) := by
    rintro ⟨x, b⟩
    fin_cases x <;> cases b
    · exact Or.inr (Or.inr ⟨_, rfl⟩)
    · exact Or.inl ⟨3, le_rfl, rfl⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl ⟨4, by omega, rfl⟩
    · exact Or.inr (Or.inr ⟨_, rfl⟩)
    · exact Or.inl ⟨5, by omega, rfl⟩
  have mixed : ∀ s x, doubleStart G L s ≠ doubleEnd G L x := fun s x e => by
    have e := congrArg (doubleName G) e
    rcases tri s with h | ⟨-, h⟩ | ⟨h1, h2, h⟩ <;> rw [h] at e <;>
      rcases lk x with ⟨n, hn, h'⟩ | h' | ⟨b, h'⟩ <;> rw [h'] at e <;>
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
    all_goals first
      | omega
      | exact h2 e1
      | exact h1 (congrArg Prod.fst e1)
  rintro (s | x) (s' | x') e
  · refine congrArg Sum.inl (Subtype.ext ?_)
    have e : doubleName G (doubleStart G L s) = doubleName G (doubleStart G L s') :=
      congrArg (doubleName G) e
    rcases tri s with h | ⟨h0, h⟩ | ⟨-, -, h⟩ <;> rw [h] at e <;>
      rcases tri s' with h' | ⟨h0', h'⟩ | ⟨-, -, h'⟩ <;> rw [h'] at e <;>
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
    all_goals first
      | omega
      | exact h0.trans h0'.symm
  · exact absurd e (mixed s x')
  · exact absurd e.symm (mixed s' x)
  · refine congrArg Sum.inr ?_
    have e : doubleName G (doubleEnd G L x) = doubleName G (doubleEnd G L x') :=
      congrArg (doubleName G) e
    obtain ⟨x, b⟩ := x
    obtain ⟨x', b'⟩ := x'
    have e1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    rw [doubleName_end, doubleName_end] at e2
    fin_cases x <;> cases b <;> fin_cases x' <;> cases b' <;>
      first
        | rfl
        | exact absurd e2 (by decide)
        | exact absurd e1 hio
        | exact absurd e1.symm hio
        | exact absurd (congrArg Prod.fst e1) hvw
        | exact absurd (congrArg Prod.fst e1).symm hvw

theorem double_surjective : Function.Surjective (Sum.elim (doubleStart G L) (doubleEnd G L)) := by
  rintro (⟨⟨x, b⟩, hx⟩ | (⟨s, hs⟩ | i) | i)
  · rcases (L.verts x).1 hx with h | rfl
    · by_cases h1 : (x, b) = (v, true)
      · exact ⟨Sum.inr (1, false), congrArg Sum.inl (Subtype.ext h1.symm)⟩
      · exact ⟨Sum.inl ⟨(x, b), (G.verts x).2 (Or.inl h)⟩, doubleStart_B G L _ h h1⟩
    · rcases Bool.eq_or_eq_not b (decide (K.rank x < K.rank v)) with h | h
      · exact ⟨Sum.inr (2, false), congrArg Sum.inl (Subtype.ext (by rw [h]; rfl))⟩
      · exact ⟨Sum.inr (0, false), congrArg Sum.inl (Subtype.ext (by rw [h]; rfl))⟩
  · have h := G.mem_part.1 hs
    exact ⟨Sum.inl ⟨s, (G.verts _).2 (Or.inr h)⟩, doubleStart_D G L _ h⟩
  · fin_cases i
    · exact ⟨Sum.inl ⟨(v, true), (G.verts _).2 (Or.inl G.mem)⟩, doubleStart_p G L _ rfl⟩
    · exact ⟨Sum.inr (0, true), rfl⟩
  · fin_cases i
    · exact ⟨Sum.inr (1, true), rfl⟩
    · exact ⟨Sum.inr (2, true), rfl⟩

/-- The ports of the union and the three artificial links, as the ports of `B_w` and of the unit. -/
noncomputable def doubleLinks : E.Port ⊕ (Fin 3 × Bool) ≃ K.Port ⊕ FPort G.part v 2 :=
  Equiv.ofBijective _ ⟨double_injective G L, double_surjective G L⟩

theorem doubleLinks_D (s : E.Port) (h : s.1.1 ∈ D) :
    doubleLinks G L (Sum.inl s) = Sum.inr (Sum.inl (G.portD 2 s.1 h)) := doubleStart_D G L s h

theorem doubleLinks_p (s : E.Port) (h : s.1 = (v, true)) :
    doubleLinks G L (Sum.inl s) = Sum.inr (Sum.inl (Sum.inr 0)) := doubleStart_p G L s h

theorem doubleLinks_B (s : E.Port) (h : s.1.1 ∈ B) (h' : s.1 ≠ (v, true)) :
    doubleLinks G L (Sum.inl s) = Sum.inl (L.portB s.1 h) := doubleStart_B G L s h h'

/-- The exterior matching with the three artificial links. -/
noncomputable def doubleMatching (M : PerfMatching E.Port) :
    PerfMatching (K.Port ⊕ FPort G.part v 2) := linkMatching (doubleLinks G L) M (boolPairs (Fin 3))

theorem doubleMatching_O (M : PerfMatching E.Port) : (doubleMatching G L M).mate
    (Sum.inl ⟨outward K v w, L.leaf.mem⟩) = Sum.inr (Sum.inl (Sum.inr 1)) :=
  linkMatching_inr (doubleLinks G L) M (boolPairs (Fin 3)) (0, false)

theorem doubleMatching_N (M : PerfMatching E.Port) : (doubleMatching G L M).mate
    (Sum.inl L.portN) = Sum.inr (Sum.inr 0) :=
  linkMatching_inr (doubleLinks G L) M (boolPairs (Fin 3)) (1, false)

theorem doubleMatching_I (M : PerfMatching E.Port) : (doubleMatching G L M).mate
    (Sum.inl ⟨inward K v w, L.leaf.mem⟩) = Sum.inr (Sum.inr 1) :=
  linkMatching_inr (doubleLinks G L) M (boolPairs (Fin 3)) (2, false)

end Ports

/-- **The combined system** of a system on `B_w` and a double unit system on `v + D`, where `w` and
`D` come last. -/
theorem IsUnion.sysCloses_double (G : IsUnion E v B D) (L : IsLeafExt E K v w B D)
    (hw : ∀ b ∈ B, K.rank b < K.rank w)
    {M : PerfMatching E.Port} {σ : Start V → List V} (hσ : IsSystem K σ)
    {U : Start V ⊕ Fin 2 → List V} {arr : Fin 2 → Start V} (hU : IsUnitSystem G.part v 2 U)
    (ha : IsArrivals G.part v U arr) {A : PerfMatching (FPort G.part v 2)}
    (hA : IsUnitMatching U arr A)
    (hon : hσ.terminalMatching.mate ⟨outward K v w, L.leaf.mem⟩ ≠ L.portN)
    (hc : (hσ.terminalMatching.sum A).Closes (doubleMatching G L M)) :
    ∃ σ', IsSystem E σ' ∧ SysCloses E σ' M ∧ ∀ s : Start V, s.1 ∈ D → U (Sum.inl s) <+: σ' s := by
  obtain ⟨q, x, y, H⟩ := exists_leafCut hσ L.leaf
  have hmq := H.mate_eq hσ L.leaf.mem
  have hNq : ((v, true) : Start V) ≠ q := fun e => hon (by
    rw [mate_eq_comm _ |>.1 hmq]; exact Subtype.ext e.symm)
  have hBD : ∀ b ∈ B, ∀ d ∈ D, E.rank b < E.rank d := fun b hb d hd =>
    (L.interval b hb d hd).2 (hw b hb)
  have hε : (inward K v w).2 = false := decide_eq_false (not_lt.2 (hw v G.mem).le)
  have hH := (L.isHost G hσ H).expose G.mem hNq
    (fun d hd => signOK_true.2 (hBD v G.mem d hd)) (fun s hs hs' z hz => by
      obtain ⟨a, b⟩ := s
      obtain rfl : b = false := hs'.trans hε
      exact signOK_false.2 (hBD z ((L.isHost G hσ H).arm_mem _ G.mem z
        (List.mem_of_mem_tail hz)) a hs))
  obtain ⟨σ', h1, h2, h3, h4, h5, h6⟩ := hH.exists_system G hU ha (L.arr_sign G hU ha)
  refine ⟨σ', h1, ?_, h6⟩
  have hyl : (σ (inward K v w)).getLast? = y.getLast? := by
    rw [H.inn, List.eq_cons_of_mem_head? H.head, List.getLast?_cons_cons]
  have hIq : inward K v w ≠ q := fun e => H.ne (by rw [← e]; rfl)
  have hNO : ((v, true) : Start V) ≠ outward K v w := fun e =>
    L.leaf.ne (congrArg Prod.fst e)
  -- the paths that continue the two arrivals
  let Y : Fin 2 → List V := ![σ (v, true), y]
  have h3' : ∀ i, (σ' (arr i)).getLast? = (Y i).getLast? := fun i => by
    rw [h3 i]
    fin_cases i
    · change (if ((v, true) : Start V) = q then x else σ (v, true)).getLast? = _
      rw [ite_eq_right hNq]; rfl
    · rfl
  have harrE : ∀ i, ∃ h, A.mate (Sum.inr i) = Sum.inl (Sum.inl ⟨arr i, h⟩) := hA.arrival
  let τ : K.Port ⊕ FPort G.part v 2 → Option V := Sum.elim
    (fun s => if s.1 = q ∨ s.1 = outward K v w then (U (Sum.inr 1)).getLast? else (σ s.1).getLast?)
    (Sum.elim (fun z => if ∃ i, Sum.map Subtype.val id z = Sum.inl (arr i) then
        (σ' ((Sum.map Subtype.val id z : Start V ⊕ Fin 2).elim id fun _ => arr 0)).getLast? else
      (pathAt U z).getLast?) fun i => (Y i).getLast?)
  have τ1 : ∀ s : K.Port, (s.1 = q ∨ s.1 = outward K v w) →
      τ (Sum.inl s) = (U (Sum.inr 1)).getLast? := fun s h => ite_eq_left h
  have τ2 : ∀ s : K.Port, ¬ (s.1 = q ∨ s.1 = outward K v w) →
      τ (Sum.inl s) = (σ s.1).getLast? := fun s h => ite_eq_right h
  have τ3 : ∀ i h, τ (Sum.inr (Sum.inl (Sum.inl ⟨arr i, h⟩))) = (Y i).getLast? := fun i h =>
    (ite_eq_left ⟨i, rfl⟩).trans (h3' i)
  have τ4 : ∀ z : UPort G.part v 2, (∀ i, Sum.map Subtype.val id z ≠ Sum.inl (arr i)) →
      τ (Sum.inr (Sum.inl z)) = (pathAt U z).getLast? := fun s h => ite_eq_right fun ⟨i, hi⟩ => h i hi
  refine famCloses_of_links (doubleLinks G L) hc (τ := τ) ?_ ?_ ?_
  · rintro (s | z | i)
    · rw [sum_mate_inl]
      by_cases hs : s.1 = q ∨ s.1 = outward K v w
      · rw [τ1 s hs, τ1]
        rcases hs with hs | hs
        · obtain rfl : s = ⟨q, H.mem⟩ := Subtype.ext hs
          exact Or.inr (by rw [hmq])
        · obtain rfl : s = ⟨outward K v w, L.leaf.mem⟩ := Subtype.ext hs
          exact Or.inl (by rw [mate_eq_comm _ |>.1 hmq])
      · rw [τ2 s hs, τ2, hσ.getLast?_mate]
        rintro (h | h)
        · have h' : hσ.terminalMatching.mate s = ⟨q, H.mem⟩ := Subtype.ext h
          rw [mate_eq_iff, hmq] at h'
          exact hs (Or.inr (congrArg Subtype.val h'))
        · have h' : hσ.terminalMatching.mate s = ⟨outward K v w, L.leaf.mem⟩ := Subtype.ext h
          rw [mate_eq_iff, mate_eq_comm _ |>.1 hmq] at h'
          exact hs (Or.inl (congrArg Subtype.val h'))
    · rw [sum_mate_inr]
      by_cases hz : ∃ i, Sum.map Subtype.val id z = Sum.inl (arr i)
      · obtain ⟨i, hi⟩ := hz
        obtain ⟨harr, hE⟩ := harrE i
        obtain rfl : z = Sum.inl ⟨arr i, harr⟩ := by
          rcases z with z | z
          · exact congrArg Sum.inl (Subtype.ext (Sum.inl_injective hi))
          · cases hi
        rw [τ3, A.mate_eq_comm.1 hE]; rfl
      · push Not at hz
        rw [τ4 z hz]
        obtain ⟨z', h7, h8⟩ := hA.other z hz
        rw [h7, τ4, h8]
        intro i hi
        obtain ⟨harr, hE⟩ := harrE i
        obtain rfl : z' = Sum.inl ⟨arr i, harr⟩ := by
          rcases z' with z' | z'
          · exact congrArg Sum.inl (Subtype.ext (Sum.inl_injective hi))
          · cases hi
        rw [A.mate_eq_comm, A.mate_eq_comm.1 hE] at h7
        cases h7
    · obtain ⟨harr, hE⟩ := harrE i
      rw [sum_mate_inr, hE, τ3]; rfl
  · have hdep : ∀ i, τ (Sum.inr (Sum.inl (Sum.inr i))) = (U (Sum.inr i)).getLast? := fun i =>
      τ4 _ (by simp)
    have hO : τ (Sum.inl ⟨outward K v w, L.leaf.mem⟩) = (U (Sum.inr 1)).getLast? := τ1 _ (Or.inr rfl)
    have hN : τ (Sum.inl L.portN) = (σ (v, true)).getLast? := τ2 _ (by
      rintro (h | h)
      · exact hNq h
      · exact hNO h)
    have hI : τ (Sum.inl ⟨inward K v w, L.leaf.mem⟩) = y.getLast? := (τ2 _ (by
        rintro (h | h)
        · exact hIq h
        · exact outward_ne_inward h.symm)).trans hyl
    rintro ⟨j, b⟩
    fin_cases j <;> cases b
    · exact (hdep 1).trans hO.symm
    · exact hO.trans (hdep 1).symm
    · exact hN.symm
    · exact hN
    · exact hI.symm
    · exact hI
  · intro s
    rcases (G.verts _).1 s.2 with h | h
    · by_cases hp : s.1 = (v, true)
      · rw [doubleLinks_p G L s hp, hp]
        exact (h2 0).trans (τ4 (Sum.inr 0) (by simp)).symm
      rw [doubleLinks_B G L s h hp]
      by_cases hs : s.1 = q
      · rw [τ1 _ (Or.inl hs), hs]; exact h2 1
      · rw [τ2 _ (by
          rintro (h' | h')
          · exact hs h'
          · have h' : s.1 = outward K v w := h'
            exact L.notMem (by rw [h'] at h; exact h)), h4 s.1 h fun i e => by
            fin_cases i
            · exact hp e.symm
            · exact hs e.symm]
        rw [ite_eq_right hp, ite_eq_right hs]; rfl
    · rw [doubleLinks_D G L s h]
      by_cases hs : ∃ i, arr i = s.1
      · obtain ⟨i, hi⟩ := hs
        have h9 : G.portD 2 s.1 h = Sum.inl ⟨arr i, ha.mem i⟩ :=
          congrArg Sum.inl (Subtype.ext hi.symm)
        rw [h9, τ3, ← h3' i, hi]
      · push Not at hs
        rw [τ4 (G.portD 2 s.1 h) fun i e => hs i (Sum.inl_injective
          (show (Sum.inl s.1 : Start V ⊕ Fin 2) = Sum.inl (arr i) from e)).symm, h5 s.1 h hs]
        rfl

/-- **Lemma `lem:glue` (iii)**, for a fully linked double unit on `v, D`.  The vertex `w` is the
greatest vertex of `B_w`, and `D` comes after `B` in the order of `E`. -/
theorem glue_double (G : IsUnion E v B D) (L : IsLeafExt E K v w B D)
    (hw : ∀ b ∈ B, K.rank b < K.rank w) (hK : IsFlexible K)
    {𝔘 : Set (Start V ⊕ Fin 2 → List V)} (h𝔘 : IsFullUnit G.part v 2 𝔘) :
    FlexibleSet E (Extends E D 𝔘) := by
  refine ⟨fun σ h => h.1, fun M => ?_⟩
  have := finite_fport G.part v 2
  have hne : ∀ {s t : K.Port}, s.1 ≠ t.1 → s ≠ t := fun h e => h (congrArg Subtype.val e)
  have h1 : ∀ b, ((v, b) : Start V) ≠ outward K v w := fun b e => L.leaf.ne (congrArg Prod.fst e)
  have h2 : ∀ b, ((v, b) : Start V) ≠ inward K v w := fun b e => L.leaf.ne (congrArg Prod.fst e)
  obtain ⟨_, ⟨σ, hσ, rfl⟩, hon, A, ⟨U, hU, arr, ha, hm⟩, hc⟩ := exists_sum_closes_avoid
    (four_le_card_port L.leaf.mem_nbr L.leaf.mem L.leaf.ne)
    (o := ⟨outward K v w, L.leaf.mem⟩) (n := L.portN) (i := ⟨inward K v w, L.leaf.mem⟩)
    (hne (h1 true).symm) (hne outward_ne_inward.symm) (hne (h2 true).symm)
    (isFlexible_iff.1 hK) h𝔘.flexible
    (by
      obtain ⟨A, hA, -⟩ := h𝔘.flexible (Classical.choice (by
        obtain ⟨U, hU⟩ := h𝔘.nonempty
        obtain ⟨arr, harr⟩ := (h𝔘.isUnitSystem U hU).exists_arrivals
        obtain ⟨A, -⟩ := (h𝔘.isUnitSystem U hU).exists_matching harr
        exact ⟨A⟩))
      exact ⟨A, hA⟩)
    (doubleMatching_O G L M) (doubleMatching_N G L M) (doubleMatching_I G L M)
  obtain ⟨σ', k1, k2, k3⟩ :=
    G.sysCloses_double L hw hσ (h𝔘.isUnitSystem U hU) ha hm hon hc
  exact ⟨σ', ⟨k1, U, hU, k3⟩, k2⟩

end Eppdc.Branch
