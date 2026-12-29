module

public import Eppdc.MatchingsExtra
public import Eppdc.Joining

/-!
# Artificial links, one excluded pair, splitting a pair

* `suppress`: Lemma `branch:suppress` (Removing artificial links).
* `linkMatching e M Λ`: the matching `M ∪ Λ` of all ports, where `e` identifies the ports of `M`
  and the artificial ports with the set of all ports.
* `famCloses_of_links`: the form of `branch:suppress` that is used for families of paths: the
  terminal vertices are constant on the pairs of `A` and on the artificial links.
* `splitPair`, `flexible_split`: Lemma `lem:split` (Splitting a pair).
* `FlexibleUpTo`, `exists_sum_closes_of_upTo`: Definition `branch:upto` and Lemma
  `lem:conditional` (One excluded pair).
* `exists_closes_of_groups`: Lemma `lem:choices` with the connectivity stated for closed sets of
  groups.
* `exists_sum_closes_avoid`: the choice of the two matchings in the proof of `lem:glue` (iii).
-/

@[expose] public section

namespace Eppdc.Branch

open Eppdc PerfMatching Joining

variable {S S' S₁ S₂ P : Type*}

/-! ### Removing artificial links -/

/-- **Lemma `branch:suppress` (Removing artificial links).**  If the perfect matching `A` of
`S ⊔ S'` closes `M ∪ Λ`, then `(P, A ⊔ Λ)` has no cycle, and the matching `A / Λ` that `A` induces
on `S` after contracting `Λ` closes `M`. -/
theorem suppress [Finite S] [Finite S'] [Nonempty S] {A : PerfMatching (S ⊕ S')}
    {M : PerfMatching S} {Λ : PerfMatching S'} (h : A.Closes (M.sum Λ)) :
    NoCycle A Λ ∧ (A.induced Λ).Closes M := by
  obtain ⟨h1, h2⟩ := sum_closes_iff.1 h.symm
  exact ⟨h1, h2.symm⟩

/-- The matching `M ∪ Λ` of all ports `P`, where `e` identifies the disjoint union of the ports of
`M` and of the artificial ports with `P`. -/
def linkMatching (e : S ⊕ S' ≃ P) (M : PerfMatching S) (Λ : PerfMatching S') : PerfMatching P :=
  (M.sum Λ).map e

@[simp] theorem linkMatching_inl (e : S ⊕ S' ≃ P) (M : PerfMatching S) (Λ : PerfMatching S')
    (s : S) : (linkMatching e M Λ).mate (e (Sum.inl s)) = e (Sum.inl (M.mate s)) := by
  simp [linkMatching]

@[simp] theorem linkMatching_inr (e : S ⊕ S' ≃ P) (M : PerfMatching S) (Λ : PerfMatching S')
    (s : S') : (linkMatching e M Λ).mate (e (Sum.inr s)) = e (Sum.inr (Λ.mate s)) := by
  simp [linkMatching]

/-- The form of `branch:suppress` for families of paths.  Let `A` close `M ∪ Λ`, and let `τ` assign
to every port the terminal vertex of a path such that `τ` is constant on the pairs of `A` and of
`Λ`.  Then the terminal vertices at the ports of `S` close `M`. -/
theorem famCloses_of_links {U : Type*} (e : S ⊕ S' ≃ P) {M : PerfMatching S}
    {Λ : PerfMatching S'} {A : PerfMatching P} (h : A.Closes (linkMatching e M Λ)) {τ : P → U}
    (hA : ∀ x, τ (A.mate x) = τ x)
    (hΛ : ∀ l, τ (e (Sum.inr (Λ.mate l))) = τ (e (Sum.inr l))) {t : S → U}
    (ht : ∀ s, t s = τ (e (Sum.inl s))) : FamCloses t M := by
  intro x y
  have key : ∀ z, AltReach A.mate (linkMatching e M Λ).mate (e (Sum.inl x)) z →
      ∀ s, t s = τ z → Relation.ReflTransGen (fun a b => t a = t b ∨ b = M.mate a) x s := by
    intro z hz
    refine hz.induct (P := fun z => ∀ s, t s = τ z →
      Relation.ReflTransGen (fun a b => t a = t b ∨ b = M.mate a) x s) ?_ ?_ ?_
    · intro s hs
      exact Relation.ReflTransGen.single (Or.inl (by rw [hs, ht]))
    · intro a ha s hs
      exact ha s (by rw [hs, hA])
    · intro a ha s hs
      obtain ⟨a, rfl⟩ := e.surjective a
      rcases a with a | a
      · rw [linkMatching_inl] at hs
        refine ((ha a (ht a)).tail (Or.inr rfl)).tail (Or.inl ?_)
        rw [hs, ht]
      · rw [linkMatching_inr, hΛ] at hs
        exact ha s hs
  exact key _ (h _ (e (Sum.inl y))) y (ht y)

/-! ### All matchings -/

/-- The set of all perfect matchings is flexible. -/
theorem flexible_univ [Finite S] : Flexible (Set.univ : Set (PerfMatching S)) := by
  classical
  intro M
  refine (flexible_of_exchange (𝒜 := Set.univ) ⟨M, trivial⟩ fun A _ x y => ?_) M
  by_cases hxy : y = x
  · subst hxy; exact Relation.ReflTransGen.refl
  by_cases hxy' : y = A.mate x
  · exact Relation.ReflTransGen.single (Or.inl hxy')
  refine Relation.ReflTransGen.single (Or.inr ⟨hxy, hxy', A.map (Equiv.swap x y), trivial, ?_, ?_⟩)
  · intro h
    have h1 := congrArg (fun B : PerfMatching S => B.mate y) h
    simp only [map_mate, Equiv.symm_swap, Equiv.swap_apply_right] at h1
    rw [Equiv.swap_apply_of_ne_of_ne (A.mate_ne x) (fun h => hxy' h.symm)] at h1
    exact hxy (A.injective h1).symm
  · intro z h1 h2 h3 h4
    rw [map_mate, Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne h1 h3,
      Equiv.swap_apply_of_ne_of_ne]
    · exact fun h => h2 (A.mate_eq_iff.1 h)
    · exact fun h => h4 (A.mate_eq_iff.1 h)

/-! ### Splitting a pair -/

open Classical in
/-- The first matching of Lemma `lem:split`: the pair `{γ, A.mate γ}` of `A` is replaced by the
pairs `{γ, p}` and `{A.mate γ, q}`, where `p = Sum.inr false` and `q = Sum.inr true` are the new
ports.  The second matching is `splitPair A (A.mate γ)`. -/
noncomputable def splitPair (A : PerfMatching S) (γ : S) : PerfMatching (S ⊕ Bool) where
  mate
    | Sum.inl z => if z = γ then Sum.inr false else if z = A.mate γ then Sum.inr true
        else Sum.inl (A.mate z)
    | Sum.inr false => Sum.inl γ
    | Sum.inr true => Sum.inl (A.mate γ)
  mate_mate := by
    rintro (z | (_ | _))
    · by_cases h1 : z = γ
      · simp [h1]
      · by_cases h2 : z = A.mate γ
        · simp [h2]
        · have h3 : A.mate z ≠ γ := fun h => h2 (A.mate_eq_iff.1 h)
          simp [h1, h2, h3]
    · simp
    · simp
  mate_ne := by
    rintro (z | (_ | _))
    · dsimp only
      split_ifs <;> simp
    · simp
    · simp

section SplitPair

variable (A : PerfMatching S) (γ : S)

@[simp] theorem splitPair_left : (splitPair A γ).mate (Sum.inl γ) = Sum.inr false := by
  simp [splitPair]

@[simp] theorem splitPair_right : (splitPair A γ).mate (Sum.inl (A.mate γ)) = Sum.inr true := by
  simp [splitPair]

@[simp] theorem splitPair_false : (splitPair A γ).mate (Sum.inr false) = Sum.inl γ := rfl

@[simp] theorem splitPair_true : (splitPair A γ).mate (Sum.inr true) = Sum.inl (A.mate γ) := rfl

theorem splitPair_of_ne {A : PerfMatching S} {γ z : S} (h1 : z ≠ γ) (h2 : z ≠ A.mate γ) :
    (splitPair A γ).mate (Sum.inl z) = Sum.inl (A.mate z) := by
  simp [splitPair, h1, h2]

end SplitPair

/-- The perfect matching of two ports. -/
def boolMatching : PerfMatching Bool where
  mate := Bool.not
  mate_mate := by simp
  mate_ne := by simp

/-- The step of the proof of `lem:split`: if every port is joined to `γ` or to `p` in
`Γ(A ∪ {p, q}, M)`, then one of the two split matchings closes `M`. -/
theorem split_closes [Finite S] {A : PerfMatching S} (γ : S) {M : PerfMatching (S ⊕ Bool)}
    (h : ∀ z, AltReach (A.sum boolMatching).mate M.mate (Sum.inl γ) z ∨
      AltReach (A.sum boolMatching).mate M.mate (Sum.inr false) z) :
    (splitPair A γ).Closes M ∨ (splitPair A (A.mate γ)).Closes M := by
  set B := splitPair A γ with hB
  -- every port is joined to `γ` or to its former partner in `Γ(B, M)`
  let R : S ⊕ Bool → Prop := fun z => AltReach B.mate M.mate (Sum.inl γ) z ∨
    AltReach B.mate M.mate (Sum.inl (A.mate γ)) z
  have hp : R (Sum.inr false) := Or.inl (by simpa [hB] using AltReach.left B.mate M.mate (Sum.inl γ))
  have hq : R (Sum.inr true) :=
    Or.inr (by simpa [hB] using AltReach.left B.mate M.mate (Sum.inl (A.mate γ)))
  have hγ : R (Sum.inl γ) := Or.inl (AltReach.refl _)
  have hδ : R (Sum.inl (A.mate γ)) := Or.inr (AltReach.refl _)
  have h1 : ∀ a, R a → R ((A.sum boolMatching).mate a) := by
    rintro (a | (_ | _)) ha
    · by_cases h1 : a = γ
      · rw [h1]; exact hδ
      · by_cases h2 : a = A.mate γ
        · rw [h2]; simpa using hγ
        · have h3 := splitPair_of_ne h1 h2
          rw [sum_mate_inl, ← h3]
          exact ha.imp (fun h => h.trans (AltReach.left _ _ _))
            (fun h => h.trans (AltReach.left _ _ _))
    · exact hq
    · exact hp
  have h2 : ∀ a, R a → R (M.mate a) := fun a ha =>
    ha.imp (fun h => h.trans (AltReach.right _ _ _)) (fun h => h.trans (AltReach.right _ _ _))
  have hR : ∀ z, R z := fun z => (h z).elim (fun h => h.induct hγ h1 h2)
    (fun h => h.induct hp h1 h2)
  by_cases hc : AltReach B.mate M.mate (Sum.inl γ) (Sum.inl (A.mate γ))
  · exact Or.inl ((closes_iff_base (Sum.inl γ)).2 fun z =>
      (hR z).elim id fun h => hc.trans h)
  · right
    have hne : splitPair A (A.mate γ) ≠ B := fun e => by
      have := congrArg (fun C : PerfMatching (S ⊕ Bool) => C.mate (Sum.inr false)) e
      simp [hB] at this
    obtain ⟨h3, h4⟩ := reach_of_exchange hc hne (by
      rintro (z | (_ | _)) z1 z2 z3 z4
      · have z1 : z ≠ γ := fun e => z1 (by rw [e])
        have z3 : z ≠ A.mate γ := fun e => z3 (by rw [e])
        rw [hB, splitPair_of_ne z1 z3, splitPair_of_ne z3 (by simpa using z1)]
      · exact absurd (by simp [hB]) z2
      · exact absurd (by simp [hB]) z4)
    exact (closes_iff_base (Sum.inl γ)).2 fun z =>
      (hR z).elim (h4 _ _) fun h => h3.trans (h4 _ _ h)

/-- **Lemma `lem:split` (Splitting a pair).**  Let `𝒜` be a flexible set of perfect matchings and
let a pair `{γ A, A.mate (γ A)}` of every `A ∈ 𝒜` be given.  The matchings that arise from the
members of `𝒜` by splitting this pair, in the two possible ways, form a flexible set of perfect
matchings of the ports together with two new ports. -/
theorem flexible_split [Finite S] {𝒜 : Set (PerfMatching S)} (h𝒜 : Flexible 𝒜)
    (γ : PerfMatching S → S) :
    Flexible {B | ∃ A ∈ 𝒜, B = splitPair A (γ A) ∨ B = splitPair A (A.mate (γ A))} := by
  intro M
  suffices ∃ A ∈ 𝒜, ∀ z, AltReach (A.sum boolMatching).mate M.mate (Sum.inl (γ A)) z ∨
      AltReach (A.sum boolMatching).mate M.mate (Sum.inr false) z by
    obtain ⟨A, hA, h⟩ := this
    rcases split_closes (γ A) h with h | h
    · exact ⟨_, ⟨A, hA, Or.inl rfl⟩, h⟩
    · exact ⟨_, ⟨A, hA, Or.inr rfl⟩, h⟩
  by_cases hpq : M.mate (Sum.inr false) = Sum.inr true
  · -- the new ports form a pair of `M`
    have hqp : M.mate (Sum.inr true) = Sum.inr false := M.mate_eq_comm.1 hpq
    have hS : ∀ z : S, ∃ w : S, M.mate (Sum.inl z) = Sum.inl w := by
      intro z
      rcases h : M.mate (Sum.inl z) with w | (_ | _)
      · exact ⟨w, rfl⟩
      · rw [M.mate_eq_comm, hpq] at h; cases h
      · rw [M.mate_eq_comm, hqp] at h; cases h
    choose m hm using hS
    let M₀ : PerfMatching S :=
      { mate := m
        mate_mate := fun x => Sum.inl_injective (by rw [← hm, ← hm, mate_mate])
        mate_ne := fun x h => M.mate_ne (Sum.inl x) (by rw [hm, h]) }
    obtain ⟨A, hA, hc⟩ := h𝒜 M₀
    refine ⟨A, hA, ?_⟩
    rintro (z | (_ | _))
    · exact Or.inl (AltReach.lift Sum.inl (fun a => AltReach.left (A.sum boolMatching).mate _ _)
        (fun a => by
          have := AltReach.right (A.sum boolMatching).mate M.mate (Sum.inl a)
          rwa [hm] at this) (hc (γ A) z))
    · exact Or.inr (AltReach.refl _)
    · exact Or.inr (AltReach.left (A.sum boolMatching).mate M.mate (Sum.inr false))
  · have hn : NoCycle M boolMatching := by
      have hS : ∀ b, ∃ x, M.mate (Sum.inr b) = Sum.inl x := by
        intro b
        rcases h : M.mate (Sum.inr b) with w | c
        · exact ⟨w, rfl⟩
        · have h1 : c ≠ b := fun e => M.mate_ne _ (by rw [h, e])
          cases b <;> cases c <;> simp_all
          exact absurd (M.mate_eq_comm.1 h) hpq
      intro b
      obtain ⟨x, hx⟩ := hS b
      exact ⟨x, by simpa [hx] using AltConn.mate M boolMatching (Sum.inr b)⟩
    obtain ⟨A, hA, hc⟩ := h𝒜 (M.induced boolMatching)
    have : Nonempty S := ⟨γ A⟩
    exact ⟨A, hA, fun z => Or.inl (sum_closes_iff.2 ⟨hn, hc⟩ _ z)⟩

/-! ### One excluded pair -/

/-- **Definition `branch:upto` (Flexibility up to a pair).**  A set of perfect matchings is
flexible up to the pair `{i, d}` if every perfect matching that does not contain this pair is
closed by a member. -/
def FlexibleUpTo (i d : S) (𝒜 : Set (PerfMatching S)) : Prop :=
  ∀ M : PerfMatching S, M.mate i ≠ d → ∃ A ∈ 𝒜, A.Closes M

theorem FlexibleUpTo.symm {i d : S} {𝒜 : Set (PerfMatching S)} (h : FlexibleUpTo i d 𝒜) :
    FlexibleUpTo d i 𝒜 := fun M hM => h M fun e => hM (M.mate_eq_comm.1 e)

theorem _root_.Eppdc.Flexible.upTo {𝒜 : Set (PerfMatching S)} (h : Flexible 𝒜) (i d : S) :
    FlexibleUpTo i d 𝒜 := fun M _ => h M

/-- A matching that contains a pair of a matching which it closes has only two ports. -/
theorem mate_ne_of_closes [Finite S] (hS : 2 < Nat.card S) {A M : PerfMatching S}
    (h : A.Closes M) (x : S) : A.mate x ≠ M.mate x := by
  intro e
  have h1 : ∀ z, z = x ∨ z = A.mate x := fun z => AltReach.induct (h x z)
    (P := fun z => z = x ∨ z = A.mate x) (Or.inl rfl)
    (by rintro a (rfl | rfl) <;> simp) (by
      rintro a (rfl | rfl)
      · exact Or.inr e.symm
      · left; rw [e, mate_mate])
  have h2 : Nat.card S ≤ 2 := by
    rw [← Set.ncard_univ]
    refine (Set.ncard_le_ncard (t := {x, A.mate x}) (fun z _ => h1 z) (Set.toFinite _)).trans ?_
    exact (Set.ncard_insert_le _ _).trans (by simp)
  omega

/-- The second step of the proof of `lem:conditional`: if `A₂` is completed by a matching `B` with
the pair `{i, d}` to a matching that closes `M`, then it is completed by a member of `𝒜₁`. -/
theorem exists_left_closes_of_upTo [Finite S₁] [Finite S₂] {i d : S₁} (hS : 2 < Nat.card S₁)
    {𝒜₁ : Set (PerfMatching S₁)} (h₁ : FlexibleUpTo i d 𝒜₁) {M : PerfMatching (S₁ ⊕ S₂)}
    {B : PerfMatching S₁} {A₂ : PerfMatching S₂} (hB : B.mate i = d)
    (h : (B.sum A₂).Closes M) : ∃ A₁ ∈ 𝒜₁, (A₁.sum A₂).Closes M := by
  have : Nonempty S₁ := ⟨i⟩
  obtain ⟨hn, hc⟩ := sum_closes_iff.1 h
  obtain ⟨A₁, hA₁, h1⟩ := h₁ (M.induced A₂) fun e =>
    mate_ne_of_closes hS hc i (hB.trans e.symm)
  exact ⟨A₁, hA₁, sum_closes_iff.2 ⟨hn, h1⟩⟩

open Classical in
/-- **Lemma `lem:conditional` (One excluded pair).**  Let `𝒜₁` be flexible up to the pair `{i, d}`
on a set of at least four ports and let `𝒜₂` be flexible.  If `M` pairs `d` with a port of the
second group and pairs some port `j ∉ {i, d}` of the first group with a port of the second group,
then `A₁ ∪ A₂` closes `M` for some `A₁ ∈ 𝒜₁` and `A₂ ∈ 𝒜₂`.  (The hypothesis that `S₂` has a
perfect matching says that its size is even.) -/
theorem exists_sum_closes_of_upTo [Finite S₁] [Finite S₂] [Nonempty (PerfMatching S₂)]
    (hS : 4 ≤ Nat.card S₁) {i d j : S₁} (hid : i ≠ d) (hji : j ≠ i) (hjd : j ≠ d)
    {𝒜₁ : Set (PerfMatching S₁)} (h₁ : FlexibleUpTo i d 𝒜₁) {𝒜₂ : Set (PerfMatching S₂)}
    (h₂ : Flexible 𝒜₂) {M : PerfMatching (S₁ ⊕ S₂)} (hd : ∃ y, M.mate (Sum.inl d) = Sum.inr y)
    (hj : ∃ y, M.mate (Sum.inl j) = Sum.inr y) :
    ∃ A₁ ∈ 𝒜₁, ∃ A₂ ∈ 𝒜₂, (A₁.sum A₂).Closes M := by
  -- `M' = M / {{i, d}}` on `T ∪ S₂`
  have hid' : (Sum.inl i : S₁ ⊕ S₂) ≠ Sum.inl d := fun e => hid (Sum.inl_injective e)
  have hMi : M.mate (Sum.inl i) ≠ Sum.inl d := fun e => by
    obtain ⟨y, hy⟩ := hd
    rw [M.mate_eq_comm.1 e] at hy; cases hy
  let T := {x : S₁ // x ≠ i ∧ x ≠ d}
  let e : T ⊕ S₂ ≃ {x : S₁ ⊕ S₂ // x ≠ Sum.inl i ∧ x ≠ Sum.inl d} :=
    { toFun := Sum.elim (fun x => ⟨Sum.inl x.1, by simpa using x.2⟩) (fun y => ⟨Sum.inr y, by simp⟩)
      invFun := fun x => match x with
        | ⟨Sum.inl x, h⟩ => Sum.inl ⟨x, by simpa using h⟩
        | ⟨Sum.inr y, _⟩ => Sum.inr y
      left_inv := by rintro (x | y) <;> rfl
      right_inv := by rintro ⟨x | y, h⟩ <;> rfl }
  let M' := (M.joinPairs (Sum.inl i) (Sum.inl d) hid' hMi).map e.symm
  obtain ⟨B', -, A₂, hA₂, hc⟩ := exists_sum_closes (M := M') flexible_univ h₂
    (h₂.nonempty) (by
      obtain ⟨y, hy⟩ := hj
      refine ⟨⟨j, hji, hjd⟩, y, ?_⟩
      have : (M.joinPairs (Sum.inl i) (Sum.inl d) hid' hMi).mate ⟨Sum.inl j, by simp [hji, hjd]⟩ =
          ⟨Sum.inr y, by simp⟩ := Subtype.ext (by
        rw [joinPairs_mate_of_ne] <;> simp [hy])
      change e.symm ((M.joinPairs _ _ hid' hMi).mate (e (Sum.inl ⟨j, hji, hjd⟩))) = _
      rw [Equiv.symm_apply_eq]
      exact this)
  -- the matching `B = B' ∪ {{i, d}}`
  let B : PerfMatching S₁ :=
    { mate := fun x => if h : x ≠ i ∧ x ≠ d then (B'.mate ⟨x, h⟩).1 else if x = i then d else i
      mate_mate := fun x => by
        by_cases h : x ≠ i ∧ x ≠ d
        · have h1 := (B'.mate ⟨x, h⟩).2
          simp only [dite_eq_left h, dite_eq_left h1, Subtype.coe_eta, mate_mate]
        · rw [not_and_or, not_not, not_not] at h
          rcases h with rfl | rfl
          · simp [hid.symm]
          · simp [hid.symm]
      mate_ne := fun x => by
        by_cases h : x ≠ i ∧ x ≠ d
        · simp only [dite_eq_left h]
          exact fun e => B'.mate_ne ⟨x, h⟩ (Subtype.ext e)
        · rw [not_and_or, not_not, not_not] at h
          rcases h with rfl | rfl
          · simp [hid.symm]
          · simp [hid.symm, hid] }
  have hBi : B.mate i = d := by simp [B]
  have hBn : ∀ x : T, B.mate x.1 = (B'.mate x).1 := fun x => dite_eq_left x.2
  have hBA : (B.sum A₂).mate (Sum.inl i) = Sum.inl d := by simp [hBi]
  have hcl : (B.sum A₂).Closes M := by
    rw [closes_iff_removePair hBA hMi]
    have h1 : (B'.sum A₂).map e = (B.sum A₂).removePair _ _ hBA := map_eq_of_comm e (by
      rintro (x | y)
      · exact Subtype.ext (congrArg Sum.inl (hBn x))
      · rfl)
    rw [← h1, ← closes_map e.symm, map_symm_map]
    exact hc
  obtain ⟨A₁, hA₁, h⟩ := exists_left_closes_of_upTo (by omega) h₁ hBi hcl
  exact ⟨A₁, hA₁, A₂, hA₂, h⟩

/-! ### Several groups -/

/-- **Lemma `lem:choices` (Independent choices)** for groups `Q i` whose disjoint union is
identified with `P` by `e`.  The hypothesis `hM` says that the group graph of `M` is connected: a
nonempty set of groups that is closed under the pairs of `M` contains all groups. -/
theorem exists_closes_of_groups {κ : Type*} [Finite κ] {Q : κ → Type*} [∀ i, Finite (Q i)]
    [Nonempty P] (e : (Σ i, Q i) ≃ P) {𝒜 : ∀ i, Set (PerfMatching (Q i))}
    (hf : ∀ i, Flexible (𝒜 i)) (hne : ∀ i, (𝒜 i).Nonempty) {M : PerfMatching P}
    (hM : ∀ X : κ → Prop, (∃ x, X (e.symm x).1) →
      (∀ x, X (e.symm x).1 → X (e.symm (M.mate x)).1) → ∀ x, X (e.symm x).1) :
    ∃ A : ∀ i, PerfMatching (Q i), (∀ i, A i ∈ 𝒜 i) ∧ ((sigma A).map e).Closes M := by
  classical
  let κ' := {i // Nonempty (Q i)}
  let e₁ : (Σ i : κ', Q i.1) ≃ Σ i, Q i :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun x => ⟨⟨x.1, ⟨x.2⟩⟩, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let M' := M.map (e₁.trans e).symm
  have hconn : (groupGraph M').Connected := by
    have : Nonempty κ' := let ⟨x⟩ := ‹Nonempty P›; ⟨⟨(e.symm x).1, ⟨(e.symm x).2⟩⟩⟩
    refine ⟨fun i j => ?_⟩
    obtain ⟨⟨i, ⟨x⟩⟩, ⟨j, ⟨y⟩⟩⟩ := i, j
    have := hM (fun k => ∃ h, (groupGraph M').Reachable ⟨i, ⟨x⟩⟩ ⟨k, h⟩)
      ⟨e ⟨i, x⟩, by rw [e.symm_apply_apply]; exact ⟨⟨x⟩, SimpleGraph.Reachable.refl _⟩⟩ (by
        rintro z ⟨h, hr⟩
        refine ⟨⟨(e.symm (M.mate z)).2⟩, hr.trans ?_⟩
        by_cases hij : (e.symm z).1 = (e.symm (M.mate z)).1
        · have : (⟨(e.symm z).1, h⟩ : κ') = ⟨(e.symm (M.mate z)).1, ⟨(e.symm (M.mate z)).2⟩⟩ :=
            Subtype.ext hij
          rw [this]
        · refine SimpleGraph.Adj.reachable ⟨fun e => hij (congrArg Subtype.val e),
            (e.symm z).2, (e.symm (M.mate z)).2, ?_⟩
          change e₁.symm (e.symm (M.mate (e (e₁ ⟨⟨(e.symm z).1, h⟩, (e.symm z).2⟩)))) = _
          have : e (e₁ ⟨⟨(e.symm z).1, h⟩, (e.symm z).2⟩) = z := e.apply_symm_apply z
          rw [this]; rfl) (e ⟨j, y⟩)
    rw [e.symm_apply_apply] at this
    exact this.2
  obtain ⟨A, hA, hc⟩ := exists_sigma_closes (T := fun i : κ' => Q i.1) (𝒜 := fun i => 𝒜 i.1)
    (fun i => hf i.1) (fun i => hne i.1) hconn
  refine ⟨fun i => if h : Nonempty (Q i) then A ⟨i, h⟩ else (hne i).some, fun i => ?_, ?_⟩
  · by_cases h : Nonempty (Q i)
    · simp only [dite_eq_left h]; exact hA ⟨i, h⟩
    · simp only [dite_eq_right h]; exact (hne i).some_mem
  · rw [← closes_map (e₁.trans e)] at hc
    convert hc using 1
    · symm
      refine map_eq_of_comm _ ?_
      rintro ⟨⟨i, h⟩, x⟩
      change ((sigma _).map e).mate (e ⟨i, x⟩) = e ⟨i, _⟩
      rw [map_mate_apply]
      simp [h]
    · rw [← map_map_symm (e₁.trans e) M]

/-- The choice of the two matchings in the proof of `lem:glue` (iii).  Let `N` link the ports
`n ≠ o` of the first group to the ports `y` and `f` of the second group, and let some further
port `i` of the first group be linked to the second group.  Then `A₁ ∪ A₂` closes `N` for some
`A₁ ∈ 𝒜₁` that does not contain the pair `{o, n}` and some `A₂ ∈ 𝒜₂`. -/
theorem exists_sum_closes_avoid [Finite S₁] [Finite S₂] (hS : 4 ≤ Nat.card S₁) {o n i : S₁}
    {f y z : S₂} (hon : o ≠ n) (hio : i ≠ o) (hin : i ≠ n) {𝒜₁ : Set (PerfMatching S₁)}
    {𝒜₂ : Set (PerfMatching S₂)} (h₁ : Flexible 𝒜₁) (h₂ : Flexible 𝒜₂) (hne : 𝒜₂.Nonempty)
    {N : PerfMatching (S₁ ⊕ S₂)} (ho : N.mate (Sum.inl o) = Sum.inr f)
    (hn : N.mate (Sum.inl n) = Sum.inr y) (hi : N.mate (Sum.inl i) = Sum.inr z) :
    ∃ A₁ ∈ 𝒜₁, A₁.mate o ≠ n ∧ ∃ A₂ ∈ 𝒜₂, (A₁.sum A₂).Closes N := by
  classical
  obtain ⟨B₀, -⟩ := hne
  -- `N'` has the pairs `{o, n}` and `{f, y}` instead of `{o, f}` and `{n, y}`
  let sw := Equiv.swap (Sum.inl n : S₁ ⊕ S₂) (Sum.inr f)
  let N' := N.map sw
  have hfy : f ≠ y := by
    rintro rfl
    exact hon (Sum.inl_injective (N.injective (ho.trans hn.symm)))
  have hN'm : ∀ x, N'.mate x = sw (N.mate (sw x)) := fun x => by
    simp only [N', map_mate, sw, Equiv.symm_swap]
  have hN'o : N'.mate (Sum.inl o) = Sum.inl n := by
    have h1 : sw (Sum.inl o) = Sum.inl o :=
      Equiv.swap_apply_of_ne_of_ne (fun e => hon (Sum.inl_injective e)) (by simp)
    rw [hN'm, h1, ho]; exact Equiv.swap_apply_right _ _
  have hN' : ∀ x, x ≠ Sum.inl o → x ≠ Sum.inl n → x ≠ Sum.inr f → x ≠ Sum.inr y →
      N'.mate x = N.mate x := by
    intro x h1 h2 h3 h4
    have h5 : sw x = x := Equiv.swap_apply_of_ne_of_ne h2 h3
    rw [hN'm, h5]
    refine Equiv.swap_apply_of_ne_of_ne (fun e => h4 ((N.mate_eq_iff.1 e).trans hn)) fun e => h1 ?_
    exact N.injective (e.trans ho.symm)
  obtain ⟨A₁, hA₁, hc⟩ := h₁ (N'.induced B₀)
  have hAo : A₁.mate o ≠ n := fun e =>
    mate_ne_of_closes (by omega) hc o (e.trans (induced_mate_of_inl B₀ hN'o).symm)
  refine ⟨A₁, hA₁, hAo, ?_⟩
  have hn' := noCycle_of_closes_induced hc ⟨i, z, by
    rw [hN' _ (by simpa using hio) (by simpa using hin) (by simp) (by simp), hi]⟩
  -- `(S₁ ⊕ S₂, N ⊔ A₁)` has no cycle
  have hcyc : NoCycle (N.map (Equiv.sumComm S₁ S₂)) A₁ := by
    let R : S₂ ⊕ S₁ → Prop := fun w => ∃ x : S₂, AltConn (N.map (Equiv.sumComm S₁ S₂)) A₁ w
      (Sum.inl x)
    have hRl : ∀ x, R (Sum.inl x) := fun x => ⟨x, AltConn.refl _⟩
    have hRo : R (Sum.inr o) := ⟨f, by
      simpa [ho] using AltConn.mate (N.map (Equiv.sumComm S₁ S₂)) A₁ (Sum.inr o)⟩
    have hRn : R (Sum.inr n) := ⟨y, by
      simpa [hn] using AltConn.mate (N.map (Equiv.sumComm S₁ S₂)) A₁ (Sum.inr n)⟩
    intro x
    obtain ⟨w, hw⟩ := hn' x
    refine AltReach.induct (P := R) hw.symm (hRl w) ?_ ?_
    · rintro (a | a) ha
      · -- a port of the second group
        have : (N'.map (Equiv.sumComm S₁ S₂)).mate (Sum.inl a) =
            (Equiv.sumComm S₁ S₂) (N'.mate (Sum.inr a)) := by simp
        rw [this]
        by_cases h1 : a = f
        · have h2 : N'.mate (Sum.inr f) = Sum.inr y := by
            have h2 : sw (Sum.inr f) = Sum.inl n := Equiv.swap_apply_right _ _
            rw [hN'm, h2, hn]
            exact Equiv.swap_apply_of_ne_of_ne (by simp) (by simpa using hfy.symm)
          rw [h1, h2]; exact hRl _
        by_cases h2 : a = y
        · have h3 : N'.mate (Sum.inr y) = Sum.inr f := by
            have h3 : sw (Sum.inr y) = Sum.inr y :=
              Equiv.swap_apply_of_ne_of_ne (by simp) (by simpa using hfy.symm)
            rw [hN'm, h3, ← N.mate_eq_iff.1 hn]
            exact Equiv.swap_apply_left _ _
          rw [h2, h3]; exact hRl _
        rw [hN' _ (by simp) (by simp) (by simpa using h1) (by simpa using h2)]
        obtain ⟨x', hx'⟩ := ha
        refine ⟨x', AltConn.trans (AltConn.symm ?_) hx'⟩
        simpa using AltConn.mate (N.map (Equiv.sumComm S₁ S₂)) A₁ (Sum.inl a)
      · have : (N'.map (Equiv.sumComm S₁ S₂)).mate (Sum.inr a) =
            (Equiv.sumComm S₁ S₂) (N'.mate (Sum.inl a)) := by simp
        rw [this]
        by_cases h1 : a = o
        · rw [h1, hN'o]; exact hRn
        by_cases h2 : a = n
        · rw [h2, N'.mate_eq_iff.2 hN'o.symm]; exact hRo
        rw [hN' _ (by simpa using h1) (by simpa using h2) (by simp) (by simp)]
        obtain ⟨x', hx'⟩ := ha
        refine ⟨x', AltConn.trans (AltConn.symm ?_) hx'⟩
        simpa using AltConn.mate (N.map (Equiv.sumComm S₁ S₂)) A₁ (Sum.inr a)
    · rintro (a | a) ha
      · exact ha
      · obtain ⟨x', hx'⟩ := ha
        exact ⟨x', AltConn.trans (AltConn.symm (AltConn.inr_mate _ A₁ a)) hx'⟩
  obtain ⟨A₂, hA₂, hc₂⟩ := h₂ ((N.map (Equiv.sumComm S₁ S₂)).induced A₁)
  have : Nonempty S₂ := ⟨f⟩
  refine ⟨A₂, hA₂, ?_⟩
  rw [← closes_map (Equiv.sumComm S₁ S₂), sum_map_sumComm]
  exact sum_closes_iff.2 ⟨hcyc, hc₂⟩

end Eppdc.Branch
