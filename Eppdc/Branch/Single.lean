module

public import Eppdc.Branch.Host

/-!
# Replacing a leaf by a single unit

* `IsUnion.sysCloses_single`: if the terminal matching of a system on `B_w` and the matching of a
  single unit system on `v + D` together close the exterior matching with the artificial links
  `I_w — E` and `O_w — F`, then the combined system closes the exterior matching.
* `glue_single`: the parts (i) and (ii) of `lem:glue`, for an arbitrary position of the leaf `w`.
-/

@[expose] public section

namespace Eppdc.Branch

open Eppdc SimpleGraph PerfMatching Joining

universe u

variable {V : Type u} [DecidableEq V] {E K : OGraph V} {v w : V} {B D : Finset V}

/-- The arrivals of a unit system have the sign of the inward start of the leaf. -/
theorem IsLeafExt.arr_sign (L : IsLeafExt E K v w B D) (G : IsUnion E v B D) {k : ℕ}
    {U : Start V ⊕ Fin k → List V} {arr : Fin k → Start V} (hU : IsUnitSystem G.part v k U)
    (ha : IsArrivals G.part v U arr) (i : Fin k) : (arr i).2 = (inward K v w).2 := by
  have hv : v ∈ G.part.verts := Finset.mem_insert_self _ _
  rcases lt_or_gt_of_ne (rank_ne L.leaf.mem_nbr L.leaf.mem L.leaf.ne) with h | h
  · rw [ha.neg hU ⟨hv, fun d hd => ?_⟩ i]
    · simp [inward, h.le]
    · rcases Finset.mem_insert.1 hd with rfl | hd
      · exact le_rfl
      · exact ((L.interval v G.mem d hd).2 h).le
  · rw [ha.pos hU ⟨hv, fun d hd => ?_⟩ i]
    · simp [inward, h]
    · rcases Finset.mem_insert.1 hd with rfl | hd
      · exact le_rfl
      · exact ((L.interval' G G.mem hd).2 h).le

section Ports

variable (G : IsUnion E v B D) (L : IsLeafExt E K v w B D)

theorem IsUnion.mem_part {x : V} : x ∈ G.part.verts ∧ x ≠ v ↔ x ∈ D := by
  rw [sub_verts, Finset.mem_insert]
  exact ⟨fun h => h.1.resolve_left h.2, fun h => ⟨Or.inr h, fun e => G.disj _ G.mem (e ▸ h)⟩⟩

/-- A start of `B` as a port of `B_w`. -/
def IsLeafExt.portB (s : Start V) (h : s.1 ∈ B) : K.Port := ⟨s, (L.verts _).2 (Or.inl h)⟩

/-- A start at the leaf as a port of `B_w`. -/
def IsLeafExt.portW (b : Bool) : K.Port := ⟨(w, b), (L.verts _).2 (Or.inr rfl)⟩

/-- A start of `D` as a port of the unit. -/
def IsUnion.portD (k : ℕ) (s : Start V) (h : s.1 ∈ D) : UPort G.part v k := Sum.inl ⟨s, G.mem_part.2 h⟩

/-- The ports of the union and the artificial ports: `(false, _)` is the link `O_w — F` and
`(true, _)` is the link `I_w — E`. -/
noncomputable def singleLinks : E.Port ⊕ (Bool × Bool) ≃ K.Port ⊕ FPort G.part v 1 :=
  Equiv.ofBijective (Sum.elim
    (fun s => if h : s.1.1 ∈ D then Sum.inr (Sum.inl (G.portD 1 s.1 h)) else
      Sum.inl (L.portB s.1 (((G.verts _).1 s.2).resolve_right h)))
    (fun x => match x with
      | (b, false) => Sum.inl (L.portW (b == (inward K v w).2))
      | (false, true) => Sum.inr (Sum.inl (Sum.inr 0))
      | (true, true) => Sum.inr (Sum.inr 0))) (by
    have hBw : ∀ {s : Start V} {b}, s.1 ∈ B → s ≠ (w, b) := fun h e => L.notMem (by rw [e] at h; exact h)
    let pr : K.Port ⊕ FPort G.part v 1 → Option (Start V) := Sum.elim (fun s => some s.1)
      (Sum.elim (Sum.elim (fun s => some s.1) fun _ => none) fun _ => none)
    constructor
    · rintro (s | ⟨b, c⟩) (s' | ⟨b', c'⟩) h
      · refine congrArg Sum.inl (Subtype.ext ?_)
        simp only [Sum.elim_inl] at h
        split_ifs at h
        · exact Option.some_injective _ (congrArg pr h)
        · exact Option.some_injective _ (congrArg pr h)
      · exfalso
        simp only [Sum.elim_inl, Sum.elim_inr] at h
        split_ifs at h with h1
        · rcases b' with _ | _ <;> rcases c' with _ | _ <;>
            first
              | exact absurd (congrArg pr h) (Option.some_ne_none _)
              | cases h
        · have h2 := ((G.verts _).1 s.2).resolve_right h1
          rcases b' with _ | _ <;> rcases c' with _ | _ <;>
            first
              | exact hBw h2 (congrArg Subtype.val (Sum.inl_injective h))
              | cases h
      · exfalso
        simp only [Sum.elim_inl, Sum.elim_inr] at h
        split_ifs at h with h1
        · rcases b with _ | _ <;> rcases c with _ | _ <;>
            first
              | exact absurd (congrArg pr h).symm (Option.some_ne_none _)
              | cases h
        · have h2 := ((G.verts _).1 s'.2).resolve_right h1
          rcases b with _ | _ <;> rcases c with _ | _ <;>
            first
              | exact hBw h2 (congrArg Subtype.val (Sum.inl_injective h)).symm
              | cases h
      · rcases b with _ | _ <;> rcases c with _ | _ <;> rcases b' with _ | _ <;>
          rcases c' with _ | _ <;> simp [IsLeafExt.portW] at h ⊢
    · rintro (⟨⟨x, b⟩, hx⟩ | (⟨s, hs⟩ | i) | i)
      · rcases (L.verts x).1 hx with h | rfl
        · refine ⟨Sum.inl ⟨(x, b), (G.verts x).2 (Or.inl h)⟩, ?_⟩
          simp only [Sum.elim_inl, dite_eq_right (G.disj x h)]
          rfl
        · refine ⟨Sum.inr (b == (inward K v x).2, false), congrArg Sum.inl (Subtype.ext ?_)⟩
          refine Prod.ext rfl ?_
          change ((b == (inward K v x).2) == (inward K v x).2) = b
          cases b <;> cases (inward K v x).2 <;> rfl
      · have h := G.mem_part.1 hs
        refine ⟨Sum.inl ⟨s, (G.verts _).2 (Or.inr h)⟩, ?_⟩
        simp only [Sum.elim_inl, dite_eq_left h]
        rfl
      · rw [Subsingleton.elim i 0]; exact ⟨Sum.inr (false, true), rfl⟩
      · rw [Subsingleton.elim i 0]; exact ⟨Sum.inr (true, true), rfl⟩)

theorem singleLinks_D (s : E.Port) (h : s.1.1 ∈ D) :
    singleLinks G L (Sum.inl s) = Sum.inr (Sum.inl (G.portD 1 s.1 h)) := by
  simp only [singleLinks, Equiv.ofBijective_apply, Sum.elim_inl, dite_eq_left h]

theorem singleLinks_B (s : E.Port) (h : s.1.1 ∈ B) :
    singleLinks G L (Sum.inl s) = Sum.inl (L.portB s.1 h) := by
  simp only [singleLinks, Equiv.ofBijective_apply, Sum.elim_inl, dite_eq_right (G.disj _ h)]

omit [DecidableEq V] in
theorem inward_eq : L.portW (inward K v w).2 = ⟨inward K v w, L.leaf.mem⟩ := rfl

omit [DecidableEq V] in
theorem outward_eq : L.portW (!(inward K v w).2) = ⟨outward K v w, L.leaf.mem⟩ := rfl

theorem singleLinks_O : singleLinks G L (Sum.inr (false, false)) =
    Sum.inl ⟨outward K v w, L.leaf.mem⟩ := by
  rw [← outward_eq L]
  change Sum.inl (L.portW (false == (inward K v w).2)) = _
  cases (inward K v w).2 <;> rfl

theorem singleLinks_I : singleLinks G L (Sum.inr (true, false)) =
    Sum.inl ⟨inward K v w, L.leaf.mem⟩ := by
  rw [← inward_eq L]
  change Sum.inl (L.portW (true == (inward K v w).2)) = _
  cases (inward K v w).2 <;> rfl

theorem singleLinks_F : singleLinks G L (Sum.inr (false, true)) = Sum.inr (Sum.inl (Sum.inr 0)) :=
  rfl

theorem singleLinks_E : singleLinks G L (Sum.inr (true, true)) = Sum.inr (Sum.inr 0) := rfl

/-- The exterior matching with the two artificial links. -/
noncomputable def singleMatching (M : PerfMatching E.Port) :
    PerfMatching (K.Port ⊕ FPort G.part v 1) := linkMatching (singleLinks G L) M (boolPairs Bool)

theorem singleMatching_O (M : PerfMatching E.Port) : (singleMatching G L M).mate
    (Sum.inl ⟨outward K v w, L.leaf.mem⟩) = Sum.inr (Sum.inl (Sum.inr 0)) := by
  rw [← singleLinks_O G L, singleMatching, linkMatching_inr]; rfl

theorem singleMatching_I (M : PerfMatching E.Port) : (singleMatching G L M).mate
    (Sum.inl ⟨inward K v w, L.leaf.mem⟩) = Sum.inr (Sum.inr 0) := by
  rw [← singleLinks_I G L, singleMatching, linkMatching_inr]; rfl

end Ports

omit [DecidableEq V] in
theorem outward_ne_inward : outward K v w ≠ inward K v w := fun e => by
  have := congrArg Prod.snd e
  simp [outward, inward] at this

/-- **The combined system** of a system on `B_w` and a single unit system on `v + D`. -/
theorem IsUnion.sysCloses_single (G : IsUnion E v B D) (L : IsLeafExt E K v w B D)
    {M : PerfMatching E.Port} {σ : Start V → List V} (hσ : IsSystem K σ)
    {U : Start V ⊕ Fin 1 → List V} {arr : Fin 1 → Start V} (hU : IsUnitSystem G.part v 1 U)
    (ha : IsArrivals G.part v U arr) {A : PerfMatching (FPort G.part v 1)}
    (hA : IsUnitMatching U arr A)
    (hc : (hσ.terminalMatching.sum A).Closes (singleMatching G L M)) :
    ∃ σ', IsSystem E σ' ∧ SysCloses E σ' M ∧ ∀ s : Start V, s.1 ∈ D → U (Sum.inl s) <+: σ' s := by
  obtain ⟨q, x, y, H⟩ := exists_leafCut hσ L.leaf
  obtain ⟨σ', h1, h2, h3, h4, h5, h6⟩ :=
    (L.isHost G hσ H).exists_system G hU ha (L.arr_sign G hU ha)
  refine ⟨σ', h1, ?_, h6⟩
  have hqB : q.1 ∈ B := ((L.verts _).1 H.mem).resolve_right H.ne
  have hyl : (σ (inward K v w)).getLast? = y.getLast? := by
    rw [H.inn, List.eq_cons_of_mem_head? H.head, List.getLast?_cons_cons]
  have hIq : inward K v w ≠ q := fun e => H.ne (by rw [← e]; rfl)
  have hOq : outward K v w ≠ q := fun e => H.ne (by rw [← e]; rfl)
  let τ : K.Port ⊕ FPort G.part v 1 → Option V := Sum.elim
    (fun s => if s.1 = q ∨ s.1 = outward K v w then (U (Sum.inr 0)).getLast? else (σ s.1).getLast?)
    (Sum.elim (fun z => if Sum.map Subtype.val id z = Sum.inl (arr 0) then y.getLast? else
      (pathAt U z).getLast?) fun _ => y.getLast?)
  have τ1 : ∀ s : K.Port, (s.1 = q ∨ s.1 = outward K v w) →
      τ (Sum.inl s) = (U (Sum.inr 0)).getLast? := fun s h => ite_eq_left h
  have τ2 : ∀ s : K.Port, ¬ (s.1 = q ∨ s.1 = outward K v w) →
      τ (Sum.inl s) = (σ s.1).getLast? := fun s h => ite_eq_right h
  have τ3 : ∀ z : UPort G.part v 1, Sum.map Subtype.val id z = Sum.inl (arr 0) →
      τ (Sum.inr (Sum.inl z)) = y.getLast? := fun s h => ite_eq_left h
  have τ4 : ∀ z : UPort G.part v 1, ¬ Sum.map Subtype.val id z = Sum.inl (arr 0) →
      τ (Sum.inr (Sum.inl z)) = (pathAt U z).getLast? := fun s h => ite_eq_right h
  obtain ⟨harr, hE⟩ := hA.arrival 0
  have hE' := A.mate_eq_comm.1 hE
  have hmq := H.mate_eq hσ L.leaf.mem
  refine famCloses_of_links (singleLinks G L) hc (τ := τ) ?_ ?_ ?_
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
      by_cases hz : Sum.map Subtype.val id z = Sum.inl (arr 0)
      · rw [τ3 z hz]
        obtain rfl : z = Sum.inl ⟨arr 0, harr⟩ := by
          rcases z with z | z
          · exact congrArg Sum.inl (Subtype.ext (Sum.inl_injective hz))
          · cases hz
        rw [hE']; rfl
      · rw [τ4 z hz]
        obtain ⟨z', h7, h8⟩ := hA.other z fun i => by rw [Subsingleton.elim i 0]; exact hz
        rw [h7, τ4, h8]
        intro hz'
        obtain rfl : z' = Sum.inl ⟨arr 0, harr⟩ := by
          rcases z' with z' | z'
          · exact congrArg Sum.inl (Subtype.ext (Sum.inl_injective hz'))
          · cases hz'
        rw [A.mate_eq_comm, hE'] at h7
        cases h7
    · rw [sum_mate_inr, Subsingleton.elim i 0, hE, τ3 _ rfl]; rfl
  · have hO : τ (singleLinks G L (Sum.inr (false, false))) = (U (Sum.inr 0)).getLast? := by
      rw [singleLinks_O]; exact τ1 _ (Or.inr rfl)
    have hF : τ (singleLinks G L (Sum.inr (false, true))) = (U (Sum.inr 0)).getLast? := by
      rw [singleLinks_F]; exact τ4 _ (by simp)
    have hI : τ (singleLinks G L (Sum.inr (true, false))) = y.getLast? := by
      rw [singleLinks_I, τ2 _ (by
        rintro (h | h)
        · exact hIq h
        · exact outward_ne_inward h.symm)]
      exact hyl
    have hE2 : τ (singleLinks G L (Sum.inr (true, true))) = y.getLast? := rfl
    rintro ⟨_ | _, _ | _⟩
    · exact hF.trans hO.symm
    · exact hO.trans hF.symm
    · exact hE2.trans hI.symm
    · exact hI.trans hE2.symm
  · intro s
    rcases (G.verts _).1 s.2 with h | h
    · rw [singleLinks_B G L s h]
      by_cases hs : s.1 = q
      · rw [τ1 _ (Or.inl hs), hs]; exact h2 0
      · rw [τ2 _ (by
          rintro (h' | h')
          · exact hs h'
          · have h' : s.1 = outward K v w := h'
            exact L.notMem (by rw [h'] at h; exact h)), h4 s.1 h fun _ e => hs e.symm]
        rw [ite_eq_right hs]; rfl
    · rw [singleLinks_D G L s h]
      by_cases hs : s.1 = arr 0
      · rw [τ3 (G.portD 1 s.1 h) (congrArg Sum.inl hs), hs]; exact h3 0
      · rw [τ4 (G.portD 1 s.1 h) fun e => hs (Sum.inl_injective
          (show (Sum.inl s.1 : Start V ⊕ Fin 1) = Sum.inl (arr 0) from e)), h5 s.1 h fun i e => hs (by
          rw [← e, Subsingleton.elim i 0])]
        rfl

/-! ### Choices in the groups of a unit -/

omit [DecidableEq V] in
theorem finite_fport (E : OGraph V) (v : V) (k : ℕ) : Finite (FPort E v k) := by
  have : Finite {s : Start V // s.1 ∈ E.verts ∧ s.1 ≠ v} :=
    Finite.of_injective (fun s => (⟨s.1, s.2.1⟩ : E.Port)) fun _ _ h =>
      Subtype.ext (congrArg (fun x : E.Port => x.1) h)
  infer_instance

/-- The group of a port: `none` for the first set, and `some (g x)` for a port `x` of the second. -/
def groupOf {T₁ T₂ κ : Type*} (g : T₂ → κ) : T₁ ⊕ T₂ → Option κ :=
  Sum.elim (fun _ => none) fun x => some (g x)

/-- Independent choices for one flexible set and the groups of a second set of ports.  The
connectivity of the graph of groups is expressed by sets of groups that are closed under the exterior
matching. -/
theorem exists_closes_of_sum_groups {T₁ T₂ : Type u} [Finite T₁] [Finite T₂] {κ : Type*} [Finite κ]
    (g : T₂ → κ) {𝒜₁ : Set (PerfMatching T₁)} {𝒜 : ∀ o, Set (PerfMatching {x // g x = o})}
    (h₁ : Flexible 𝒜₁) (h₁' : 𝒜₁.Nonempty) (h₂ : ∀ o, Flexible (𝒜 o)) (h₂' : ∀ o, (𝒜 o).Nonempty)
    [Nonempty T₁] {N : PerfMatching (T₁ ⊕ T₂)}
    (hN : ∀ X : Option κ → Prop, (∃ x : T₁ ⊕ T₂, X (groupOf g x)) →
      (∀ x : T₁ ⊕ T₂, X (groupOf g x) →
        X (groupOf g (N.mate x))) →
      ∀ x : T₁ ⊕ T₂, X (groupOf g x)) :
    ∃ A₁ ∈ 𝒜₁, ∃ A : ∀ o, PerfMatching {x // g x = o}, (∀ o, A o ∈ 𝒜 o) ∧
      (A₁.sum ((sigma A).map (Equiv.sigmaFiberEquiv g))).Closes N := by
  let Q : Option κ → Type u := fun i => Option.rec T₁ (fun o => {x // g x = o}) i
  let e : (Σ i, Q i) ≃ T₁ ⊕ T₂ :=
    { toFun := fun x => match x with
        | ⟨none, x⟩ => Sum.inl x
        | ⟨some _, x⟩ => Sum.inr x.1
      invFun := fun x => match x with
        | Sum.inl x => ⟨none, x⟩
        | Sum.inr x => ⟨some (g x), ⟨x, rfl⟩⟩
      left_inv := by
        rintro ⟨_ | o, x⟩
        · rfl
        · obtain ⟨x, rfl⟩ := x; rfl
      right_inv := by rintro (x | x) <;> rfl }
  have hfin : ∀ i, Finite (Q i) := by
    rintro (_ | o)
    · exact inferInstanceAs (Finite T₁)
    · exact inferInstanceAs (Finite {x // g x = o})
  let 𝒬 : ∀ i, Set (PerfMatching (Q i)) := fun i => match i with
    | none => 𝒜₁
    | some o => 𝒜 o
  have he : ∀ x, (e.symm x).1 = groupOf g x := by
    rintro (x | x) <;> rfl
  have : Nonempty (T₁ ⊕ T₂) := inferInstance
  obtain ⟨A, hA, hc⟩ := @exists_closes_of_groups _ _ _ Q hfin _ e 𝒬
    (by rintro (_ | o); exacts [h₁, h₂ o]) (by rintro (_ | o); exacts [h₁', h₂' o]) N
    (fun X h3 h4 => by simp only [he] at h3 h4 ⊢; exact hN X h3 h4)
  refine ⟨A none, hA none, fun o => A (some o), fun o => hA (some o), ?_⟩
  convert hc using 1
  refine (map_eq_of_comm e ?_).symm
  rintro ⟨_ | o, x⟩
  · rfl
  · rw [sigma_mate]
    change Sum.inr (((sigma fun o => A (some o)).map (Equiv.sigmaFiberEquiv g)).mate
      (Equiv.sigmaFiberEquiv g ⟨o, x⟩)) = _
    rw [map_mate_apply, sigma_mate]
    rfl

/-- The systems on `E` in which every arm at a start of `D` begins with the path of a member of
`𝔘`. -/
def Extends (E : OGraph V) (D : Finset V) {k : ℕ} (𝔘 : Set (Start V ⊕ Fin k → List V)) :
    Set (Start V → List V) :=
  {σ | IsSystem E σ ∧ ∃ U ∈ 𝔘, ∀ s : Start V, s.1 ∈ D → U (Sum.inl s) <+: σ s}

/-- **Lemma `lem:glue` (i), (ii), in a general position.**  Let `B_w` arise from `B` by adding a leaf
`w` at `v`, let the order of `B_w` be flexible, and let `𝔘` be a single unit on `v + D`, where the
interval `D` replaces `w` in the order.  Then the order of the union is flexible, already for the
systems whose arms at the starts of `D` begin with the paths of a member of `𝔘`. -/
theorem glue_single (G : IsUnion E v B D) (L : IsLeafExt E K v w B D) (hK : IsFlexible K)
    {𝔘 : Set (Start V ⊕ Fin 1 → List V)} (h𝔘 : UnitOn G.part v 1 𝔘) :
    FlexibleSet E (Extends E D 𝔘) := by
  refine ⟨fun σ h => h.1, fun M => ?_⟩
  obtain ⟨g, 𝒜, h1, h2, h3, h4, -, h5⟩ := h𝔘.exists_groups
  have hO := singleMatching_O G L M
  have hI := singleMatching_I G L M
  have hF := (mate_eq_comm _).1 hO
  have hE := (mate_eq_comm _).1 hI
  have : Nonempty K.Port := ⟨⟨inward K v w, L.leaf.mem⟩⟩
  have := finite_fport G.part v 1
  obtain ⟨_, ⟨σ, hσ, rfl⟩, A, hA, hc⟩ := exists_closes_of_sum_groups g (isFlexible_iff.1 hK)
    (by obtain ⟨σ, hσ, -⟩ := hK K.flipMatching; exact ⟨_, σ, hσ, rfl⟩) h1 h2
    (N := singleMatching G L M) (by
      intro X hX hX'
      have k1 : X none → X (some none) := fun h => by
        have := hX' (Sum.inl ⟨outward K v w, L.leaf.mem⟩) h
        rw [hO] at this
        change X (some (g (Sum.inl (Sum.inr 0)))) at this
        rwa [h3] at this
      have k2 : X none → X (some (g (Sum.inr 0))) := fun h => by
        have := hX' (Sum.inl ⟨inward K v w, L.leaf.mem⟩) h
        rwa [hI] at this
      have k3 : X (some none) → X none := fun h => by
        have := hX' (Sum.inr (Sum.inl (Sum.inr 0))) (by
          change X (some (g (Sum.inl (Sum.inr 0))))
          rwa [h3])
        rwa [hF] at this
      have k4 : X (some (g (Sum.inr 0))) → X none := fun h => by
        have := hX' (Sum.inr (Sum.inr 0)) h
        rwa [hE] at this
      have h0 : X none := by
        obtain ⟨x | x, hx⟩ := hX
        · exact hx
        · rcases h4 x with h | ⟨i, h⟩
          · exact k3 (h ▸ hx)
          · rw [Subsingleton.elim i 0] at h
            exact k4 (h ▸ hx)
      rintro (x | x)
      · exact h0
      · change X (some (g x))
        rcases h4 x with h | ⟨i, h⟩
        · rw [h]; exact k1 h0
        · rw [h, Subsingleton.elim i 0]; exact k2 h0)
  obtain ⟨U, hU, arr, ha, hm⟩ := h5 A hA
  obtain ⟨σ', k1, k2, k3⟩ := G.sysCloses_single L hσ (h𝔘.isUnitSystem U hU) ha hm hc
  exact ⟨σ', ⟨k1, U, hU, k3⟩, k2⟩

end Eppdc.Branch
