module

public import Eppdc.Matchings.Subset
public import Eppdc.Matchings.Exchange

/-!
# Six ports and the interchange of two ports

* `closes_iff_of_card_six`, `mate_eq_of_not_closes_of_card_six`, `flexible_of_card_six`:
  Lemma `finite:six` (i), (ii), (iii).
* `sum_map_swap_closes`, `exists_cross_pair`, `glue_closes_of_swap`: Lemma `finite:cross`.
-/

@[expose] public section

namespace Eppdc

variable {S : Type*}

namespace PerfMatching

/-! ### Six ports -/

/-- A nonempty set of ports that is a union of pairs of `A` and a union of pairs of `M`, where
`A` and `M` have no common pair, has at least four elements. -/
theorem four_le_card_of_closed [DecidableEq S] {A M : PerfMatching S}
    (h : ∀ x, A.mate x ≠ M.mate x) {X : Finset S} {x : S} (hx : x ∈ X)
    (hA : ∀ y ∈ X, A.mate y ∈ X) (hM : ∀ y ∈ X, M.mate y ∈ X) : 4 ≤ X.card := by
  have h1 : A.mate (M.mate x) ≠ x := fun h' => h x (A.mate_eq_iff.1 h').symm
  have hc : ({x, A.mate x, M.mate x, A.mate (M.mate x)} : Finset S).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair]
    · exact (A.mate_ne _).symm
    · simp [h x, (M.mate_ne x).symm]
    · simp [(A.mate_ne x).symm, (M.mate_ne x).symm, h1.symm]
  rw [← hc]
  refine Finset.card_le_card fun y hy => ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl | rfl | rfl
  · exact hx
  · exact hA _ hx
  · exact hM _ hx
  · exact hA _ (hM _ hx)

/-- **Lemma `finite:six` (i) (Six ports).**  A perfect matching `A` of six ports closes `M` iff
`A` and `M` have no common pair. -/
theorem closes_iff_of_card_six [Fintype S] (hS : Fintype.card S = 6) {A M : PerfMatching S} :
    A.Closes M ↔ ∀ x, A.mate x ≠ M.mate x := by
  classical
  constructor
  · intro hc x hx
    have hu := closes_iff_closed_sets.1 hc {x, A.mate x} ⟨x, Or.inl rfl⟩
      (by rintro y (rfl | rfl)
          · exact Or.inr rfl
          · exact Or.inl (A.mate_mate _))
      (by rintro y (rfl | rfl)
          · exact Or.inr hx.symm
          · exact Or.inl (hx ▸ M.mate_mate _))
    have hsub : (Finset.univ : Finset S) ⊆ {x, A.mate x} := fun y _ => by
      have : y ∈ ({x, A.mate x} : Set S) := hu ▸ Set.mem_univ y
      simpa using this
    have := (Finset.card_le_card hsub).trans Finset.card_le_two
    rw [Finset.card_univ] at this
    omega
  · intro h
    rw [closes_iff_closed_sets]
    rintro X ⟨x, hx⟩ hA hM
    by_contra hne
    obtain ⟨y, hy⟩ := (Set.ne_univ_iff_exists_notMem X).1 hne
    have h1 := four_le_card_of_closed h (X := Finset.univ.filter (· ∈ X)) (x := x)
      (by simpa using hx) (by simpa using hA) (by simpa using hM)
    have h2 := four_le_card_of_closed h (X := Finset.univ.filter (· ∉ X)) (x := y)
      (by simpa using hy) (by simpa using closed_compl (p := (· ∈ X)) hA)
      (by simpa using closed_compl (p := (· ∈ X)) hM)
    have h3 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset S)) (· ∈ X)
    rw [Finset.card_univ, hS] at h3
    omega

/-- Among six ports, two ports outside five different ports are equal. -/
theorem eq_of_notMem_five [Fintype S] [DecidableEq S] (hS : Fintype.card S = 6)
    {E : Finset S} (hE : E.card = 5) {y z : S} (hy : y ∉ E) (hz : z ∉ E) : y = z := by
  have : Eᶜ.card ≤ 1 := by rw [Finset.card_compl]; omega
  exact Finset.card_le_one.1 this y (by simpa using hy) z (by simpa using hz)

/-- If two perfect matchings of six ports have two different common pairs, the pairs at `x` and at
`u`, then they are equal. -/
theorem eq_of_two_common_pairs [Fintype S] (hS : Fintype.card S = 6) {A B : PerfMatching S}
    {x u : S} (hx : A.mate x = B.mate x) (hu : A.mate u = B.mate u) (hux : u ≠ x)
    (huA : u ≠ A.mate x) : A = B := by
  classical
  ext v
  by_cases h1 : v = x
  · rw [h1, hx]
  by_cases h2 : v = A.mate x
  · rw [h2, A.mate_mate, hx, B.mate_mate]
  by_cases h3 : v = u
  · rw [h3, hu]
  by_cases h4 : v = A.mate u
  · rw [h4, A.mate_mate, hu, B.mate_mate]
  have hxu : A.mate u ≠ x := fun h => huA (A.mate_eq_iff.1 h)
  have hE : ({v, x, A.mate x, u, A.mate u} : Finset S).card = 5 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_pair]
    · exact (A.mate_ne _).symm
    · simp [huA.symm, hux.symm]
    · simp [(A.mate_ne x).symm, hux.symm, hxu.symm]
    · simp [h1, h2, h3, h4]
  have key : ∀ C : PerfMatching S, C.mate x = A.mate x → C.mate u = A.mate u →
      C.mate v ∉ ({v, x, A.mate x, u, A.mate u} : Finset S) := by
    intro C hCx hCu
    have e1 : C.mate v ≠ x := fun h => h2 (by rw [← hCx]; exact C.mate_eq_iff.1 h)
    have e2 : C.mate v ≠ u := fun h => h4 (by rw [← hCu]; exact C.mate_eq_iff.1 h)
    have e3 : C.mate v ≠ A.mate x := fun h => h1 (C.injective (h.trans hCx.symm))
    have e4 : C.mate v ≠ A.mate u := fun h => h3 (C.injective (h.trans hCu.symm))
    simp [e1, e2, e3, e4]
  exact eq_of_notMem_five hS hE (key A rfl rfl) (key B hx.symm hu.symm)

/-- **Lemma `finite:six` (ii).**  Let `A₁ ≠ A₂` be perfect matchings of six ports with the
common pair `{x, A₁.mate x}`.  If neither of them closes `M`, then this pair belongs to `M`. -/
theorem mate_eq_of_not_closes_of_card_six [Fintype S] (hS : Fintype.card S = 6)
    {A₁ A₂ M : PerfMatching S} (hne : A₁ ≠ A₂) {x : S} (hx : A₁.mate x = A₂.mate x)
    (h₁ : ¬ A₁.Closes M) (h₂ : ¬ A₂.Closes M) : M.mate x = A₁.mate x := by
  classical
  rw [closes_iff_of_card_six hS] at h₁ h₂
  push Not at h₁ h₂
  obtain ⟨u, hu⟩ := h₁
  obtain ⟨v, hv⟩ := h₂
  by_contra hM
  -- the common pairs avoid the pair of `x`
  have hout : ∀ {C : PerfMatching S} {w : S}, C.mate x = A₁.mate x → C.mate w = M.mate w →
      w ≠ x ∧ w ≠ A₁.mate x := by
    intro C w hC hw
    constructor
    · rintro rfl; exact hM (hw.symm.trans hC)
    · rintro rfl
      rw [← hC, C.mate_mate] at hw
      rw [← hC] at hM
      exact hM (M.mate_eq_comm.1 hw.symm)
  obtain ⟨hu1, hu2⟩ := hout rfl hu
  obtain ⟨hv1, hv2⟩ := hout hx.symm hv
  by_cases h3 : v = u
  · subst h3
    exact hne (eq_of_two_common_pairs hS hx (hu.trans hv.symm) hu1 hu2)
  by_cases h4 : v = A₁.mate u
  · refine hne (eq_of_two_common_pairs hS hx (u := v) ?_ hv1 hv2)
    rw [hv, h4, A₁.mate_mate, hu, M.mate_mate]
  · -- then `v` lies in the third pair of `A₁`, which is a pair of `M` and of `A₂`
    have hxu : A₁.mate u ≠ x := fun h => hu2 (A₁.mate_eq_iff.1 h)
    have hE : ({v, x, A₁.mate x, u, A₁.mate u} : Finset S).card = 5 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_pair]
      · exact (A₁.mate_ne _).symm
      · simp [hu2.symm, hu1.symm]
      · simp [(A₁.mate_ne x).symm, hu1.symm, hxu.symm]
      · simp [hv1, hv2, h3, h4]
    have a1 : A₁.mate v ≠ x := fun h => hv2 (A₁.mate_eq_iff.1 h)
    have a2 : A₁.mate v ≠ u := fun h => h4 (A₁.mate_eq_iff.1 h)
    have b1 : A₂.mate v ≠ x := fun h => hv2 (by rw [hx]; exact A₂.mate_eq_iff.1 h)
    have b2 : A₂.mate v ≠ A₁.mate x := fun h => hv1 (A₂.injective (h.trans hx))
    have b3 : A₂.mate v ≠ u := fun h => h4 (by rw [hv] at h; rw [hu]; exact M.mate_eq_iff.1 h)
    have b4 : A₂.mate v ≠ A₁.mate u := fun h => h3 (by rw [hv, hu] at h; exact M.injective h)
    refine hne (eq_of_two_common_pairs hS hx (u := v) ?_ hv1 hv2)
    exact eq_of_notMem_five hS hE (by simp [a1, a2, hv1, h3]) (by simp [b1, b2, b3, b4])

end PerfMatching

open PerfMatching in
/-- **Lemma `finite:six` (iii).**  Let `A₁ ≠ A₂` be perfect matchings of six ports with a common
pair `p`, and `A₃ ≠ A₄` with a common pair `q`, where `p` and `q` have exactly one port `c` in
common.  Then `{A₁, A₂, A₃, A₄}` is flexible. -/
theorem flexible_of_card_six [Fintype S] (hS : Fintype.card S = 6)
    {A₁ A₂ A₃ A₄ : PerfMatching S} (h₁₂ : A₁ ≠ A₂) (h₃₄ : A₃ ≠ A₄) {c : S}
    (hp : A₁.mate c = A₂.mate c) (hq : A₃.mate c = A₄.mate c) (hpq : A₁.mate c ≠ A₃.mate c) :
    Flexible {A₁, A₂, A₃, A₄} := by
  intro M
  by_contra h
  push Not at h
  have e₁ := mate_eq_of_not_closes_of_card_six hS h₁₂ hp (h A₁ (by simp)) (h A₂ (by simp))
  have e₂ := mate_eq_of_not_closes_of_card_six hS h₃₄ hq (h A₃ (by simp)) (h A₄ (by simp))
  exact hpq (e₁.symm.trans e₂)

namespace PerfMatching

/-! ### Interchanging two ports -/

/-- **Lemma `finite:cross` (ii) (Interchanging two ports), two groups.**  Let `Aᵢ` close `Mᵢ`.
After the ports `a` of the first and `b` of the second group are interchanged, `A₁ ∪ A₂` closes
`M₁ ∪ M₂`. -/
theorem sum_map_swap_closes {S₁ S₂ : Type*} [Finite S₁] [Finite S₂]
    [DecidableEq (S₁ ⊕ S₂)] {A₁ M₁ : PerfMatching S₁} {A₂ M₂ : PerfMatching S₂}
    (h₁ : A₁.Closes M₁) (h₂ : A₂.Closes M₂) (a : S₁) (b : S₂) :
    ((A₁.sum A₂).map (Equiv.swap (Sum.inl a) (Sum.inr b))).Closes (M₁.sum M₂) := by
  set σ : Equiv.Perm (S₁ ⊕ S₂) := Equiv.swap (Sum.inl a) (Sum.inr b) with hσ
  have hsymm : σ.symm = σ := Equiv.symm_swap _ _
  -- it suffices to interchange the two ports in `M₁ ∪ M₂`
  rw [← closes_map σ, map_map]
  have hσσ : σ.trans σ = Equiv.refl _ := by
    ext x : 1; simp [hσ]
  rw [hσσ, map_refl, closes_comm]
  -- the two groups are different components of `Γ(M₁ ∪ M₂, A₁ ∪ A₂)`
  have hside : ∀ {x y}, AltReach (M₁.sum M₂).mate (A₁.sum A₂).mate x y →
      x.isLeft = y.isLeft := by
    intro x y h
    refine h.induct (P := fun y => x.isLeft = y.isLeft) rfl ?_ ?_ <;>
      rintro (z | z) hz <;> simpa using hz
  have hsa : σ (Sum.inl a) = Sum.inr b := Equiv.swap_apply_left _ _
  have hsb : σ (Sum.inr b) = Sum.inl a := Equiv.swap_apply_right _ _
  have hso : ∀ z, z ≠ Sum.inl a → z ≠ Sum.inr b → σ z = z := fun z h h' =>
    Equiv.swap_apply_of_ne_of_ne h h'
  obtain ⟨hab, hall⟩ := reach_of_exchange (A := M₁.sum M₂) (A' := (M₁.sum M₂).map σ)
    (M := A₁.sum A₂) (x := Sum.inl a) (y := Sum.inr b)
    (fun h => by simpa using hside h)
    (fun h => by
      have := congrArg (fun C => C.mate (Sum.inl a)) h
      simp only [map_mate, hsymm, hsa, sum_mate_inr, sum_mate_inl] at this
      rw [hso _ (by simp) (by simp)] at this
      simp at this)
    (fun z h1 h2 h3 h4 => by
      have h2' : (M₁.sum M₂).mate z ≠ Sum.inl a := fun h => h2 (mate_eq_iff _ |>.1 h)
      have h4' : (M₁.sum M₂).mate z ≠ Sum.inr b := fun h => h4 (mate_eq_iff _ |>.1 h)
      rw [map_mate, hsymm, hso z h1 h3, hso _ h2' h4'])
  have hl : ∀ x y : S₁, AltReach (M₁.sum M₂).mate (A₁.sum A₂).mate (Sum.inl x) (Sum.inl y) :=
    fun x y => AltReach.lift Sum.inl (fun a => AltReach.left _ _ (Sum.inl a))
      (fun a => AltReach.right _ _ (Sum.inl a)) (h₁.symm x y)
  have hr : ∀ x y : S₂, AltReach (M₁.sum M₂).mate (A₁.sum A₂).mate (Sum.inr x) (Sum.inr y) :=
    fun x y => AltReach.lift Sum.inr (fun a => AltReach.left _ _ (Sum.inr a))
      (fun a => AltReach.right _ _ (Sum.inr a)) (h₂.symm x y)
  refine (closes_iff_base (Sum.inl a)).2 ?_
  rintro (y | y)
  · exact hall _ _ (hl a y)
  · exact hab.trans (hall _ _ (hr b y))

variable {p p' : S → Prop} {a b : S}

/-- **Lemma `finite:cross` (i).**  Let no pair of `M` join the ports with `p` to the ports
without `p`, and let `p'` arise from `p` by interchanging `a` (with `p`) and `b` (without `p`).
Then some pair of `M` joins a port with `p'` to a port without `p'`. -/
theorem exists_cross_pair (M : PerfMatching S) (hM : ∀ x, p x → p (M.mate x)) (ha : p a)
    (hb : ¬ p b) (hp' : ∀ x, p' x ↔ (p x ∧ x ≠ a) ∨ x = b) :
    ∃ x, p' x ∧ ¬ p' (M.mate x) := by
  refine ⟨M.mate a, (hp' _).2 (Or.inl ⟨hM a ha, M.mate_ne a⟩), ?_⟩
  rw [M.mate_mate, hp']
  rintro (h | rfl)
  · exact h.2 rfl
  · exact hb ha

/-- The interchange of `a` and `b` carries `p'` to `p`. -/
theorem swap_pred_iff [DecidableEq S] (ha : p a) (hb : ¬ p b)
    (hp' : ∀ x, p' x ↔ (p x ∧ x ≠ a) ∨ x = b) (x : S) : p' x ↔ p (Equiv.swap a b x) := by
  rw [hp']
  by_cases h1 : x = a
  · subst h1
    have : x ≠ b := fun h => hb (h ▸ ha)
    simp [hb, this]
  by_cases h2 : x = b
  · subst h2; simp [ha]
  · simp [h1, h2, Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- With the ports `a` and `b` interchanged, no pair of `M` joins ports with `p'` to ports
without `p'`. -/
theorem swap_closed [DecidableEq S] {M : PerfMatching S} (hM : ∀ x, p x → p (M.mate x))
    (ha : p a) (hb : ¬ p b) (hp' : ∀ x, p' x ↔ (p x ∧ x ≠ a) ∨ x = b) :
    ∀ x, p' x → p' ((M.map (Equiv.swap a b)).mate x) := by
  intro x hx
  rw [swap_pred_iff ha hb hp'] at hx ⊢
  simpa using hM _ hx

/-- **Lemma `finite:cross` (ii) (Interchanging two ports), one set of ports.**  Let no pair of
`M` join `S₁ = {x // p x}` to `S₂ = {x // ¬ p x}`, let `a ∈ S₁`, `b ∈ S₂`, and let
`p' x ↔ (p x ∧ x ≠ a) ∨ x = b` describe `S₁' = (S₁ \ {a}) ∪ {b}`; `S₂'` is its complement.  Let
`M₁'` and `M₂'` be the pairs of `M` in `S₁` and `S₂` with `a` and `b` interchanged (the
restrictions of `M.map (swap a b)`).  If `A₁` closes `M₁'` and `A₂` closes `M₂'`, then
`A₁ ∪ A₂` closes `M`. -/
theorem glue_closes_of_swap [Finite S] [DecidableEq S] {M : PerfMatching S}
    (hM : ∀ x, p x → p (M.mate x)) (ha : p a) (hb : ¬ p b)
    (hp' : ∀ x, p' x ↔ (p x ∧ x ≠ a) ∨ x = b)
    {A₁ : PerfMatching {x // p' x}} {A₂ : PerfMatching {x // ¬ p' x}}
    (h₁ : A₁.Closes ((M.map (Equiv.swap a b)).restrict p' (swap_closed hM ha hb hp')))
    (h₂ : A₂.Closes ((M.map (Equiv.swap a b)).restrict (fun x => ¬ p' x)
      (closed_compl (swap_closed hM ha hb hp')))) :
    (glue A₁ A₂).Closes M := by
  classical
  have hb' : p' b := (hp' b).2 (Or.inr rfl)
  have ha' : ¬ p' a := by
    rw [hp']
    rintro (h | rfl)
    · exact h.2 rfl
    · exact hb ha
  have h := sum_map_swap_closes h₁ h₂ ⟨b, hb'⟩ ⟨a, ha'⟩
  -- move the interchange to the exterior matching and transport to `S`
  set τ : Equiv.Perm ({x // p' x} ⊕ {x // ¬ p' x}) :=
    Equiv.swap (Sum.inl ⟨b, hb'⟩) (Sum.inr ⟨a, ha'⟩) with hτ
  have hτs : ∀ z, splitPred p' (τ z) = Equiv.swap a b (splitPred p' z) := by
    intro z
    have := (splitPred p').injective.swap_apply (Sum.inl ⟨b, hb'⟩) (Sum.inr ⟨a, ha'⟩) z
    rw [splitPred_inl, splitPred_inr, Equiv.swap_comm b a] at this
    exact this.symm
  rw [← closes_map (splitPred p'), ← closes_map (Equiv.swap a b)] at h
  convert h using 1
  · symm
    rw [map_map, map_map]
    refine map_eq_of_comm _ fun z => ?_
    simp only [Equiv.trans_apply, hτs, Equiv.swap_apply_self]
    exact map_mate_apply _ _ _
  · have : map (splitPred p') (((M.map (Equiv.swap a b)).restrict p'
        (swap_closed hM ha hb hp')).sum ((M.map (Equiv.swap a b)).restrict (fun x => ¬ p' x)
          (closed_compl (swap_closed hM ha hb hp')))) = M.map (Equiv.swap a b) :=
      glue_restrict _ _ _
    rw [this]
    ext x
    simp

end PerfMatching

end Eppdc
