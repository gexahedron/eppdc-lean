module

public import Eppdc.Double.Count

/-!
# Removing a temporary leaf (Lemma `double:leaf`)

* `leafDrop l v σ`: the family `U(Σ)`.
* `leafSet l v 𝔖`: the families `U(Σ)` with `Σ ∈ 𝔖` for which the arm at `v⁻` is trivial.
* `strongDouble_leaf`: Lemma `double:leaf`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Eppdc.Double

open Eppdc.Joining PerfMatching

universe u

variable {V : Type u} [DecidableEq V] {D : OGraph V} {l v : V} {σ : Start V → List V}
  {𝔖 : Set (Start V → List V)}

/-- The family `U(Σ)` of Lemma `double:leaf`.  The departures `F₁`, `F₂` are `(v, true)` and
`(v, false)`. -/
def leafDrop (l v : V) (σ : Start V → List V) (s : Start V) : List V :=
  if s = (v, true) then (σ (l, true)).tail else if s = (v, false) then σ (v, true)
    else if (σ s).getLast? = some l then (σ s).dropLast else σ s

/-- The families `U(Σ)` for the members of `𝔖` whose arm at `v⁻` is trivial. -/
def leafSet (l v : V) (𝔖 : Set (Start V → List V)) : Set (Start V → List V) :=
  leafDrop l v '' {σ ∈ 𝔖 | σ (v, false) = [v]}

@[simp] theorem leafDrop_one : leafDrop l v σ (v, true) = (σ (l, true)).tail := by simp [leafDrop]

@[simp] theorem leafDrop_two : leafDrop l v σ (v, false) = σ (v, true) := by simp [leafDrop]

theorem leafDrop_of_ne {s : Start V} (h : s.1 ≠ v) : leafDrop l v σ s =
    if (σ s).getLast? = some l then (σ s).dropLast else σ s := by
  have h1 : s ≠ (v, true) := fun e => h (congrArg Prod.fst e)
  have h2 : s ≠ (v, false) := fun e => h (congrArg Prod.fst e)
  simp [leafDrop, h1, h2]

/-- The hypotheses on the ordered graph in Lemma `double:leaf`: the two smallest vertices are
`l < v`, and `l` is a leaf with the neighbour `v`. -/
structure IsTempLeaf (D : OGraph V) (l v : V) : Prop where
  leaf : IsLeafAt D v l
  lt : D.rank l < D.rank v
  least : ∀ u ∈ D.verts, u ≠ l → u ≠ v → D.rank v < D.rank u

namespace IsTempLeaf

theorem ne (H : IsTempLeaf D l v) : v ≠ l := H.leaf.ne

theorem mem_v (H : IsTempLeaf D l v) : v ∈ D.verts.erase l :=
  Finset.mem_erase.2 ⟨H.ne, H.leaf.mem_nbr⟩

/-- The two smallest vertices have trivial negative arms, up to the arm `vl` at `v⁻`. -/
theorem lt_all (H : IsTempLeaf D l v) {u : V} (hu : u ∈ D.verts) (h : u ≠ l) :
    D.rank l < D.rank u := by
  by_cases e : u = v
  · rw [e]; exact H.lt
  · exact H.lt.trans (H.least u hu h e)

/-- The arm at another start that ends at `l` ends with `v, l`. -/
theorem last_eq (H : IsTempLeaf D l v) (hσ : IsSystem D σ) {s : Start V} (hs : s.1 ∈ D.verts)
    (hsl : s.1 ≠ l) (h : (σ s).getLast? = some l) : ∃ w, σ s = w ++ [v, l] := by
  have harm := hσ.arm s (OGraph.mem_starts.2 hs)
  refine H.leaf.path_eq harm.isChain harm.nodup ?_ (List.mem_of_getLast? h)
  rw [harm.1]
  simpa using hsl

/-- An arm at another start that does not end at `l` does not contain `l`. -/
theorem not_mem (H : IsTempLeaf D l v) (hσ : IsSystem D σ) {s : Start V} (hs : s.1 ∈ D.verts)
    (hsl : s.1 ≠ l) (h : (σ s).getLast? ≠ some l) : l ∉ σ s := by
  intro hm
  have harm := hσ.arm s (OGraph.mem_starts.2 hs)
  obtain ⟨w, hw⟩ := H.leaf.path_eq harm.isChain harm.nodup (by
    rw [harm.1]; simpa using hsl) hm
  exact h (by rw [hw]; simp)

variable (H : IsTempLeaf D l v) (hσ : IsSystem D σ)

include H hσ

theorem arm_l_pos : ∃ w, σ (l, true) = l :: v :: w := (leaf_arms_reverse hσ H.leaf H.lt).2.1

theorem arm_l_neg : σ (l, false) = [l] := (leaf_arms_reverse hσ H.leaf H.lt).1

/-- The words of `U(Σ)` at the starts of `D - {l, v}`. -/
theorem drop_spec {s : Start V} (hs : s.1 ∈ D.verts) (hsl : s.1 ≠ l) (hsv : s.1 ≠ v) :
    (∃ w, σ s = w ++ [v, l] ∧ leafDrop l v σ s = w ++ [v]) ∨
      ((σ s).getLast? ≠ some l ∧ l ∉ σ s ∧ leafDrop l v σ s = σ s) := by
  rw [leafDrop_of_ne hsv]
  by_cases h : (σ s).getLast? = some l
  · obtain ⟨w, hw⟩ := H.last_eq hσ hs hsl h
    refine Or.inl ⟨w, hw, ?_⟩
    rw [ite_eq_left h, hw]
    rw [show w ++ [v, l] = (w ++ [v]) ++ [l] by simp, List.dropLast_concat]
  · exact Or.inr ⟨h, H.not_mem hσ hs hsl h, ite_eq_right h⟩

theorem sum_split (f : Start V → ℕ) : ∑ s ∈ D.starts, f s =
    f (l, true) + f (l, false) + (f (v, true) + f (v, false) +
      ∑ s ∈ (D.verts.erase l).erase v ×ˢ (Finset.univ : Finset Bool), f s) := by
  rw [OGraph.starts, sum_starts_erase H.leaf.mem, sum_starts_erase H.mem_v]

theorem isRelaxedSystem_drop (h1 : 2 ≤ (σ (v, true)).length) (h2 : 3 ≤ (σ (l, true)).length)
    (h3 : σ (v, false) = [v]) :
    IsRelaxedSystem (delVert D l) {(v, false)} (leafDrop l v σ) := by
  have hv : v ∈ D.verts := H.leaf.mem_nbr
  have hl : l ∈ D.verts := H.leaf.mem
  have aL := hσ.arm (l, true) (OGraph.mem_starts.2 hl)
  have aV := hσ.arm (v, true) (OGraph.mem_starts.2 hv)
  obtain ⟨w₀, hw₀⟩ := H.arm_l_pos hσ
  have hmem : ∀ {u}, u ∈ D.verts → u ≠ l → u ∈ D.verts.erase l := fun h h' =>
    Finset.mem_erase.2 ⟨h', h⟩
  -- the arm at `v⁺` as an arm of `D - l`
  have aV' : IsArm (delVert D l) (v, true) (σ (v, true)) := by
    refine (isArm_sub_iff H.mem_v).2 ⟨aV, fun u hu => hmem (aV.mem_verts hv u hu) ?_⟩
    rintro rfl
    rw [aV.eq_cons] at hu
    rcases List.mem_cons.1 hu with e | hu
    · exact H.ne e.symm
    · have := signOK_true.1 (aV.sign u hu)
      have := H.lt
      omega
  have nL : (v :: w₀).Nodup ∧ l ∉ v :: w₀ := by
    have := aL.nodup
    rw [hw₀] at this
    exact ⟨(List.nodup_cons.1 this).2, (List.nodup_cons.1 this).1⟩
  have aF : IsArm (delVert D l) (v, true) (σ (l, true)).tail := by
    rw [hw₀, List.tail_cons]
    have hm : ∀ u ∈ v :: w₀, u ∈ D.verts := fun u hu =>
      aL.mem_verts hl u (by rw [hw₀]; exact List.mem_cons_of_mem _ hu)
    refine ⟨rfl, isChain_sub ?_ fun u hu => hmem (hm u hu) fun e => nL.2 (e ▸ hu), nL.1,
      fun u hu => ?_⟩
    · have := aL.isChain
      rw [hw₀] at this
      exact this.tail
    · rw [signOK_true]
      have hu' : u ∈ v :: w₀ := List.mem_cons_of_mem _ hu
      exact H.least u (hm u hu') (fun e => nL.2 (e ▸ hu')) fun e =>
        (List.nodup_cons.1 nL.1).1 (e ▸ hu)
  refine isRelaxedSystem_of_sums (fun s hs hf => ?_) (fun s hs hf => ?_) (fun a b hab => ?_)
    fun w hw => ?_
  · have hs' : s.1 ∈ D.verts.erase l := OGraph.mem_starts.1 hs
    obtain ⟨hsl, hsD⟩ := Finset.mem_erase.1 hs'
    by_cases hsv : s.1 = v
    · obtain ⟨x, _ | _⟩ := s
      · obtain rfl : x = v := hsv
        simp at hf
      · obtain rfl : x = v := hsv
        rw [leafDrop_one]
        exact aF
    · have harm := hσ.arm s (OGraph.mem_starts.2 hsD)
      refine (isArm_sub_iff hs').2 ?_
      rcases H.drop_spec hσ hsD hsl hsv with ⟨w, hw, hw'⟩ | ⟨-, hw, hw'⟩
      · rw [hw'] at *
        have e : σ s = (w ++ [v]) ++ [l] := by rw [hw]; simp
        have hn := harm.nodup
        rw [e] at harm hn
        refine ⟨harm.of_append (by simp), fun u hu => hmem ?_ ?_⟩
        · exact harm.mem_verts hsD u (List.mem_append_left _ hu)
        · rintro rfl
          exact (List.nodup_append.1 hn).2.2 u hu u (by simp) rfl
      · rw [hw']
        exact ⟨harm, fun u hu => hmem (harm.mem_verts hsD u hu) fun e => hw (e ▸ hu)⟩
  · obtain rfl : s = (v, false) := hf
    rw [leafDrop_two]
    exact ⟨aV'.1, aV'.isChain, aV'.nodup⟩
  · obtain ⟨hab, ha, hb⟩ := (sub_adj _).1 hab
    have hal := (Finset.mem_erase.1 ha).1
    have hbl := (Finset.mem_erase.1 hb).1
    have h := system_edge_sum hσ hab
    rw [H.sum_split hσ, H.arm_l_neg hσ, h3, hw₀, ec_cons_cons] at h
    change ∑ s ∈ D.verts.erase l ×ˢ (Finset.univ : Finset Bool), _ = 2
    have key : ∑ s ∈ (D.verts.erase l).erase v ×ˢ (Finset.univ : Finset Bool),
        ec (leafDrop l v σ s) a b =
        ∑ s ∈ (D.verts.erase l).erase v ×ˢ (Finset.univ : Finset Bool), ec (σ s) a b := by
      refine Finset.sum_congr rfl fun s hs => ?_
      obtain ⟨hsv, hs⟩ := Finset.mem_erase.1 (mem_prod_univ.1 hs)
      obtain ⟨hsl, hsD⟩ := Finset.mem_erase.1 hs
      rcases H.drop_spec hσ hsD hsl hsv with ⟨w, hw, hw'⟩ | ⟨-, -, hw'⟩
      · have e : σ s = (w ++ [v]) ++ [l] := by rw [hw]; simp
        rw [hw', e, ec_concat_of_last (w := w ++ [v]) (b := v) (by simp),
          ite_eq_right (by tauto), add_zero]
      · rw [hw']
    rw [sum_starts_erase H.mem_v, key, leafDrop_one, leafDrop_two, hw₀, List.tail_cons]
    rw [ite_eq_right (by tauto)] at h
    simp only [ec_singleton] at h
    omega
  · have hw' : w ∈ D.verts.erase l := hw
    obtain ⟨hwl, hwD⟩ := Finset.mem_erase.1 hw'
    have hF : ((v :: w₀).getLast?) = (σ (l, true)).getLast? := by
      rw [hw₀, List.getLast?_cons_cons]
    have hsum := system_term_sum hσ hwD
    rw [H.sum_split hσ, H.arm_l_neg hσ, h3] at hsum
    change ∑ s ∈ D.verts.erase l ×ˢ (Finset.univ : Finset Bool), _ = 2
    rw [sum_starts_erase H.mem_v, leafDrop_one, leafDrop_two, hw₀, List.tail_cons]
    have e1 : lc (v :: w₀) w = lc (σ (l, true)) w := by unfold lc; rw [hF]
    rw [e1]
    simp only [lc_singleton, ite_eq_right hwl] at hsum
    by_cases hwv : w = v
    · subst hwv
      have h4 : lc (σ (l, true)) w = 0 := by
        rw [← e1]
        refine lc_eq_zero_of_nontrivial nL.1 rfl ?_
        rw [hw₀] at h2
        simp only [List.length_cons] at h2 ⊢
        omega
      have h5 : lc (σ (w, true)) w = 0 := lc_eq_zero_of_nontrivial aV.nodup aV.1 h1
      have hl2 := system_term_sum hσ hl
      rw [H.sum_split hσ, H.arm_l_neg hσ, h3] at hl2
      have h6 : lc (σ (l, true)) l = 0 := lc_eq_zero_of_nontrivial aL.nodup aL.1 (by omega)
      have h7 : lc (σ (w, true)) l = 0 := by
        refine ite_eq_right fun h => ?_
        have := aV'.mem_verts H.mem_v l (List.mem_of_getLast? h)
        simp at this
      have key : ∑ s ∈ (D.verts.erase l).erase w ×ˢ (Finset.univ : Finset Bool),
          lc (leafDrop l w σ s) w =
          ∑ s ∈ (D.verts.erase l).erase w ×ˢ (Finset.univ : Finset Bool), lc (σ s) w +
          ∑ s ∈ (D.verts.erase l).erase w ×ˢ (Finset.univ : Finset Bool), lc (σ s) l := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s hs => ?_
        obtain ⟨hsv, hs⟩ := Finset.mem_erase.1 (mem_prod_univ.1 hs)
        obtain ⟨hsl, hsD⟩ := Finset.mem_erase.1 hs
        rcases H.drop_spec hσ hsD hsl hsv with ⟨w', hw, hw'⟩ | ⟨hw, -, hw'⟩
        · rw [hw', hw, lc_of_last (a := w) (by simp), lc_of_last (a := l) (by simp),
            lc_of_last (a := l) (by simp)]
          simp [hwl]
        · rw [hw']
          have : lc (σ s) l = 0 := ite_eq_right hw
          rw [this]; rfl
      rw [key]
      have hwl' : ¬ l = w := H.ne.symm
      simp only [lc_singleton, h4, h5, h6, h7, hwl', ite_false, ite_true] at hsum hl2 ⊢
      omega
    · have key : ∑ s ∈ (D.verts.erase l).erase v ×ˢ (Finset.univ : Finset Bool),
          lc (leafDrop l v σ s) w =
          ∑ s ∈ (D.verts.erase l).erase v ×ˢ (Finset.univ : Finset Bool), lc (σ s) w := by
        refine Finset.sum_congr rfl fun s hs => ?_
        obtain ⟨hsv, hs⟩ := Finset.mem_erase.1 (mem_prod_univ.1 hs)
        obtain ⟨hsl, hsD⟩ := Finset.mem_erase.1 hs
        rcases H.drop_spec hσ hsD hsl hsv with ⟨w', hw, hw'⟩ | ⟨hw, -, hw'⟩
        · rw [hw', hw, lc_of_last (a := v) (by simp), lc_of_last (a := l) (by simp)]
          simp [hwl, hwv]
        · rw [hw']
      rw [key]
      simp only [ite_eq_right hwv] at hsum
      omega

end IsTempLeaf

/-- The renaming of the ports of `D - l` as ports of `D` in Lemma `double:leaf`: `F₁` is `l⁺` and
`F₂` is `v⁺`. -/
def leafPort (l v : V) (s : Start V) : Start V :=
  if s = (v, true) then (l, true) else if s = (v, false) then (v, true) else s

/-- **Lemma `double:leaf` (Removing a temporary leaf).**  Let the smallest vertices of `D` be
`l < v`, let `l` be a leaf with the neighbour `v`, and let `D` have at least three vertices.  Let
`𝔖` be a flexible set of systems on `D` such that in every member the arm at `v⁺` is nontrivial
and the arm at `l⁺` has at least three vertices.  Then the families `U(Σ)` form a strong double
system on `v, D - {l, v}`; the path at `F₁` is the arm at `l⁺` without `l`, and the path at `F₂` is
the arm at `v⁺`. -/
theorem strongDouble_leaf (H : IsTempLeaf D l v) (hcard : 3 ≤ D.verts.card)
    (h𝔖 : FlexibleSet D 𝔖) (h1 : ∀ σ ∈ 𝔖, 2 ≤ (σ (v, true)).length)
    (h2 : ∀ σ ∈ 𝔖, 3 ≤ (σ (l, true)).length) :
    StrongDouble (delVert D l) v (leafSet l v 𝔖) := by
  have hv : v ∈ D.verts := H.leaf.mem_nbr
  have hl : l ∈ D.verts := H.leaf.mem
  refine ⟨H.mem_v, fun u hu => ?_, ⟨?_, fun M => ?_⟩, ?_⟩
  · obtain ⟨h, h'⟩ := Finset.mem_erase.1 (show u ∈ D.verts.erase l from hu)
    by_cases e : u = v
    · rw [e]
    · exact (H.least u h' h e).le
  · rintro _ ⟨σ, ⟨hσ, h3⟩, rfl⟩
    exact H.isRelaxedSystem_drop (h𝔖.1 σ hσ) (h1 σ hσ) (h2 σ hσ) h3
  · -- the exterior matching `M' = M ∪ {l⁻ v⁻}`
    have hmem : ∀ z : (delVert D l).Port, (leafPort l v z.1).1 ∈ D.verts := by
      rintro ⟨s, hs⟩
      unfold leafPort
      split_ifs
      · exact hl
      · exact hv
      · exact (Finset.mem_erase.1 (show s.1 ∈ D.verts.erase l from hs)).2
    let i : (delVert D l).Port → D.Port := fun z => ⟨leafPort l v z.1, hmem z⟩
    let a : D.Port := ⟨(l, false), hl⟩
    let b : D.Port := ⟨(v, false), hv⟩
    have hab : a ≠ b := fun e => H.ne (congrArg (fun z : D.Port => z.1.1) e).symm
    -- the inverse of `i`
    have hmem' : ∀ z : D.Port, z ≠ a → z ≠ b →
        (if z.1 = (l, true) then (v, true) else if z.1 = (v, true) then (v, false) else z.1).1
          ∈ D.verts.erase l := by
      rintro ⟨⟨x, ε⟩, hx⟩ ha hb
      dsimp only
      split_ifs with e1 e2
      · exact H.mem_v
      · exact H.mem_v
      · refine Finset.mem_erase.2 ⟨?_, hx⟩
        rintro rfl
        cases ε
        · exact ha rfl
        · exact e1 rfl
    classical
    let vP : (delVert D l).Port := ⟨(v, true), H.mem_v⟩
    let j : D.Port → (delVert D l).Port := fun z =>
      if h : z ≠ a ∧ z ≠ b then ⟨_, hmem' z h.1 h.2⟩ else vP
    have hi : ∀ z, i z ≠ a ∧ i z ≠ b := by
      rintro ⟨⟨x, ε⟩, hx⟩
      have hx' := (Finset.mem_erase.1 (show x ∈ D.verts.erase l from hx)).1
      constructor
      · intro e
        have := congrArg Subtype.val e
        simp only [i, a, leafPort] at this
        split_ifs at this <;> simp_all
      · intro e
        have := congrArg Subtype.val e
        simp only [i, b, leafPort] at this
        split_ifs at this <;> simp_all
    have hji : ∀ z, j (i z) = z := by
      intro z
      have h0 := hi z
      simp only [j, h0, dite_eq_left, ne_eq, not_false_eq_true, and_self]
      obtain ⟨⟨x, ε⟩, hx⟩ := z
      have hx' := (Finset.mem_erase.1 (show x ∈ D.verts.erase l from hx)).1
      refine Subtype.ext ?_
      simp only [i, leafPort]
      by_cases e1 : x = v
      · subst e1
        cases ε <;> simp [H.ne]
      · simp [e1, hx']
    have hij : ∀ z, z ≠ a → z ≠ b → i (j z) = z := by
      intro z ha hb
      simp only [j, ha, hb, dite_eq_left, ne_eq, not_false_eq_true, and_self]
      obtain ⟨⟨x, ε⟩, hx⟩ := z
      refine Subtype.ext ?_
      simp only [i, leafPort]
      by_cases e1 : x = l
      · subst e1
        cases ε
        · exact absurd rfl ha
        · simp
      · by_cases e2 : x = v
        · subst e2
          cases ε
          · exact absurd rfl hb
          · simp [e1]
        · simp [e1, e2]
    let M' : PerfMatching D.Port :=
      { mate := fun z => if z = a then b else if z = b then a else i (M.mate (j z))
        mate_mate := fun z => by
          by_cases ha : z = a
          · simp [ha, hab.symm]
          by_cases hb : z = b
          · simp [hb, hab.symm]
          simp only [ha, hb, ite_false, hi, hji, M.mate_mate]
          exact hij z ha hb
        mate_ne := fun z => by
          by_cases ha : z = a
          · simp [ha, hab.symm]
          by_cases hb : z = b
          · simp [hb, hab.symm, hab]
          simp only [ha, hb, ite_false]
          intro e
          have := congrArg j e
          rw [hji] at this
          exact M.mate_ne _ this }
    obtain ⟨σ, hσ, hc⟩ := h𝔖.2 M'
    have hs := h𝔖.1 σ hσ
    have hla : σ (l, false) = [l] := H.arm_l_neg hs
    have aL := hs.arm (l, true) (OGraph.mem_starts.2 hl)
    have aV := hs.arm (v, true) (OGraph.mem_starts.2 hv)
    -- the arm at `v⁻` is trivial
    have h3 : σ (v, false) = [v] := by
      by_contra h3
      have harm := hs.arm (v, false) (OGraph.mem_starts.2 hv)
      have hlast : (σ (v, false)).getLast? = some l := by
        by_contra h4
        have h5 := H.not_mem hs (s := (v, false)) hv H.ne h4
        obtain ⟨x, t, e⟩ : ∃ x t, σ (v, false) = v :: x :: t := by
          have e := harm.eq_cons
          cases ht : (σ (v, false)).tail with
          | nil => rw [ht] at e; exact absurd e h3
          | cons x t => exact ⟨x, t, by rw [ht] at e; exact e⟩
        have h6 := signOK_false.1 (harm.sign x (by rw [e]; simp))
        have h7 := harm.mem_verts hv x (by rw [e]; simp)
        by_cases e1 : x = l
        · exact h5 (by rw [e, e1]; simp)
        by_cases e2 : x = v
        · rw [e2] at h6; exact lt_irrefl _ h6
        · have := H.least x h7 e1 e2; omega
      -- `{l⁻, v⁻}` would be a component
      have hcl : ∀ z, Rch (fun s : D.Port => (σ s.1).getLast?) M' a z → z = a ∨ z = b := by
        intro z hz
        have h2l : ∀ z : D.Port, (σ z.1).getLast? = some l → z = a ∨ z = b := by
          obtain ⟨x, y, hxy, hxy'⟩ := (card_filter_starts_eq_two D _).1 (hs.term_twice l hl)
          have ha := (hxy' a).1 (by simp [a, hla])
          have hb := (hxy' b).1 hlast
          intro z hz
          have hz := (hxy' z).1 hz
          rcases ha with ha | ha <;> rcases hb with hb | hb
          · exact absurd (ha.trans hb.symm) hab
          · rw [ha, hb]; exact hz
          · rw [ha, hb]; exact hz.symm
          · exact absurd (ha.trans hb.symm) hab
        have hla' : (σ a.1).getLast? = some l := by simp [a, hla]
        induction hz with
        | refl => exact Or.inl rfl
        | tail _ hstep ih =>
          rcases hstep with hstep | rfl
          · refine h2l _ (hstep.symm.trans ?_)
            rcases ih with rfl | rfl
            · exact hla'
            · exact hlast
          · rcases ih with rfl | rfl
            · right; simp [M']
            · left; simp [M', hab.symm]
      obtain ⟨x, hx, hx'⟩ : ∃ x ∈ D.verts, x ≠ l ∧ x ≠ v := by
        by_contra hno
        push Not at hno
        have : D.verts ⊆ {l, v} := fun x hx => by
          by_cases e : x = l
          · simp [e]
          · simp [hno x hx e]
        have := (Finset.card_le_card this).trans Finset.card_le_two
        omega
      rcases hcl ⟨(x, true), hx⟩ (hc _ _) with e | e
      · exact hx'.1 (congrArg (fun z : D.Port => z.1.1) e)
      · exact hx'.2 (congrArg (fun z : D.Port => z.1.1) e)
    refine ⟨leafDrop l v σ, ⟨σ, ⟨hσ, h3⟩, rfl⟩, ?_⟩
    -- the start `j` whose arm ends at `l`
    obtain ⟨-, ⟨w₀, hw₀⟩, s₀, hs₀, hs₀l, ⟨w₁, hw₁⟩, -⟩ := leaf_arms_reverse hs H.leaf H.lt
    have hs₀v : s₀.1 ≠ v := by
      obtain ⟨x, ε⟩ := s₀
      rintro rfl
      cases ε
      · rw [hw₁] at h3
        have := congrArg List.length h3
        simp at this
      · have := aV.sign l (by
          have e := aV.eq_cons
          have hm : l ∈ σ (x, true) := by rw [hw₁]; simp
          rw [e] at hm
          exact (List.mem_cons.1 hm).resolve_left H.ne.symm)
        have h5 : D.rank x < D.rank l := signOK_true.1 this
        have : D.rank l < D.rank x := H.lt
        omega
    let p : (delVert D l).Port :=
      ⟨s₀, Finset.mem_erase.2 ⟨hs₀l, OGraph.mem_starts.1 hs₀⟩⟩
    have hp : (leafDrop l v σ p.1).getLast? = some v := by
      rw [leafDrop_of_ne hs₀v, hw₁, show w₁ ++ [v, l] = (w₁ ++ [v]) ++ [l] by simp]
      simp
    -- terminal vertices of `U` in terms of those of `Σ`
    have hlastU : ∀ z, (leafDrop l v σ z.1).getLast? =
        if (σ (i z).1).getLast? = some l then some v else (σ (i z).1).getLast? := by
      rintro ⟨s, hs'⟩
      obtain ⟨hsl, hsD⟩ := Finset.mem_erase.1 (show s.1 ∈ D.verts.erase l from hs')
      by_cases hsv : s.1 = v
      · obtain ⟨x, _ | _⟩ := s
        · obtain rfl : x = v := hsv
          have h6 : (σ (x, true)).getLast? ≠ some l := by
            intro h
            have hm := List.mem_of_getLast? h
            rw [aV.eq_cons] at hm
            have : D.rank x < D.rank l := signOK_true.1 (aV.sign l ((List.mem_cons.1 hm).resolve_left H.ne.symm))
            have h7 := H.lt
            omega
          simp [i, leafPort, h6]
        · obtain rfl : x = v := hsv
          have h6 : (σ (l, true)).getLast? ≠ some l :=
            last_ne_head aL.nodup aL.1 (by have := h2 σ hσ; omega)
          simp only [i, leafPort, leafDrop_one, ite_true, h6, ite_false]
          rw [hw₀, List.tail_cons, List.getLast?_cons_cons]
      · have e : i ⟨s, hs'⟩ = ⟨s, hsD⟩ := Subtype.ext (by
          have h1 : s ≠ (v, true) := fun e => hsv (congrArg Prod.fst e)
          have h2 : s ≠ (v, false) := fun e => hsv (congrArg Prod.fst e)
          simp [i, leafPort, h1, h2])
        rw [e]
        rcases H.drop_spec hs hsD hsl hsv with ⟨w, hw, hw'⟩ | ⟨hw, -, hw'⟩
        · dsimp only
          rw [hw', hw]; simp
        · dsimp only
          rw [hw', ite_eq_right hw]
    let c : D.Port → (delVert D l).Port := fun z => if z = a ∨ z = b then p else j z
    have hci : ∀ z, c (i z) = z := fun z => by
      simp only [c, hi z, or_self, ite_false, hji]
    have hlastc : ∀ z, (leafDrop l v σ (c z).1).getLast? =
        if (σ z.1).getLast? = some l then some v else (σ z.1).getLast? := by
      intro z
      by_cases ha : z = a
      · simp [c, ha, hp, a, hla]
      by_cases hb : z = b
      · have : v ≠ l := H.ne
        simp [c, hb, hp, b, h3]
      · simp only [c, ha, hb, or_self, ite_false]
        rw [hlastU, hij z ha hb]
    refine famCloses_of_collapse (M' := M') (t' := fun s : D.Port => (σ s.1).getLast?) c
      (fun z => ⟨i z, hci z⟩) (fun x y hxy => ?_) (fun x => ?_) hc
    · refine Rch.of_eq ?_
      rw [hlastc, hlastc, hxy]
    · by_cases ha : x = a
      · have : M'.mate x = b := by simp [M', ha]
        rw [this, ha]
        simp only [c, true_or, or_true, ite_true]
        exact Rch.refl _
      by_cases hb : x = b
      · have : M'.mate x = a := by simp [M', hb, hab.symm]
        rw [this, hb]
        simp only [c, true_or, or_true, ite_true]
        exact Rch.refl _
      · have : M'.mate x = i (M.mate (j x)) := by simp [M', ha, hb]
        rw [this, hci]
        simp only [c, ha, hb, or_self, ite_false]
        exact Rch.mate _
  · rintro _ ⟨σ, ⟨hσ, -⟩, rfl⟩
    rw [leafDrop_one, leafDrop_two, List.length_tail]
    have := h2 σ hσ
    exact ⟨by omega, h1 σ hσ⟩

end Eppdc.Double
