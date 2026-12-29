module

public import Eppdc.Matchings.Link

/-!
# Paired families and the continuation of a path through a link

Only the terminal vertices of the paths matter for the terminal matching.  A family of paths
indexed by `S` enters through the function `t : S → U` that gives the terminal vertex.

* `Paired t`: every nonempty fibre of `t` has exactly two elements.
* `Paired.matching`: the terminal matching `A(t)`.
* `paired_continue`, `continue_matching_eq_splice`, `continue_closes_iff`:
  Lemma `joining:continue` (i).
-/

@[expose] public section

namespace Eppdc

variable {S U : Type*}

/-- The family with terminal vertices `t` is paired: for every port there is exactly one other
port with the same terminal vertex. -/
def Paired (t : S → U) : Prop := ∀ s, ∃! s', s' ≠ s ∧ t s' = t s

/-- A family is paired iff every `u` is the terminal vertex of none or of exactly two members. -/
theorem paired_iff_card [Fintype S] [DecidableEq U] {t : S → U} :
    Paired t ↔ ∀ u, (Finset.univ.filter fun s => t s = u).card = 0 ∨
      (Finset.univ.filter fun s => t s = u).card = 2 := by
  classical
  constructor
  · intro h u
    rcases (Finset.univ.filter fun s => t s = u).eq_empty_or_nonempty with h0 | ⟨s, hs⟩
    · exact Or.inl (by rw [h0, Finset.card_empty])
    · right
      obtain ⟨s', ⟨hne, hs'⟩, hu⟩ := h s
      have hs : t s = u := by simpa using hs
      rw [Finset.card_eq_two]
      refine ⟨s, s', hne.symm, Finset.ext fun x => ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hx
        by_cases hxs : x = s
        · exact Or.inl hxs
        · exact Or.inr (hu x ⟨hxs, hx.trans hs.symm⟩)
      · rintro (rfl | rfl)
        · exact hs
        · exact hs'.trans hs
  · intro h s
    have hs : s ∈ Finset.univ.filter fun x => t x = t s := by simp
    have h2 := (h (t s)).resolve_left (Finset.card_ne_zero_of_mem hs)
    obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.1 h2
    have hm : ∀ x, t x = t s ↔ x = a ∨ x = b := fun x => by
      have := Finset.ext_iff.1 he x
      simpa using this
    rcases (hm s).1 rfl with rfl | rfl
    · exact ⟨b, ⟨hab.symm, (hm b).2 (Or.inr rfl)⟩,
        fun y hy => ((hm y).1 hy.2).resolve_left hy.1⟩
    · exact ⟨a, ⟨hab, (hm a).2 (Or.inl rfl)⟩,
        fun y hy => ((hm y).1 hy.2).resolve_right hy.1⟩

namespace Paired

variable {t : S → U}

/-- The terminal matching of a paired family: two ports are paired if they have the same
terminal vertex. -/
noncomputable def matching (h : Paired t) : PerfMatching S where
  mate s := (h s).choose
  mate_mate s := ((h (h s).choose).choose_spec.2 s
    ⟨(h s).choose_spec.1.1.symm, (h s).choose_spec.1.2.symm⟩).symm
  mate_ne s := (h s).choose_spec.1.1

theorem mate_eq_iff (h : Paired t) {s s' : S} :
    h.matching.mate s = s' ↔ s' ≠ s ∧ t s' = t s :=
  ⟨fun e => e ▸ (h s).choose_spec.1, fun e => ((h s).choose_spec.2 s' e).symm⟩

theorem apply_mate (h : Paired t) (s : S) : t (h.matching.mate s) = t s :=
  (h.mate_eq_iff.1 rfl).2

/-- Two ports have the same terminal vertex iff they are equal or paired. -/
theorem eq_iff (h : Paired t) {s s' : S} : t s' = t s ↔ s' = s ∨ s' = h.matching.mate s := by
  constructor
  · intro e
    by_cases hs : s' = s
    · exact Or.inl hs
    · exact Or.inr (h.mate_eq_iff.2 ⟨hs, e⟩).symm
  · rintro (rfl | rfl)
    · rfl
    · exact h.apply_mate s

/-- A perfect matching whose pairs have equal terminal vertices is the terminal matching. -/
theorem matching_eq (h : Paired t) {A : PerfMatching S} (hA : ∀ s, t (A.mate s) = t s) :
    h.matching = A :=
  PerfMatching.ext fun s => h.mate_eq_iff.2 ⟨A.mate_ne s, hA s⟩

/-- A perfect matching whose pairs are exactly the pairs of ports with equal terminal vertex
shows that the family is paired. -/
theorem of_matching (A : PerfMatching S) (hA : ∀ s s', t s' = t s ↔ s' = s ∨ s' = A.mate s) :
    Paired t := fun s =>
  ⟨A.mate s, ⟨A.mate_ne s, (hA s _).2 (Or.inr rfl)⟩,
    fun _ hy => ((hA s _).1 hy.2).resolve_left hy.1⟩

/-- The terminal matching closes `M` iff any two ports are joined by steps between ports with
the same terminal vertex and steps along `M` (the form used in `SysCloses`). -/
theorem closes_iff (h : Paired t) {M : PerfMatching S} :
    h.matching.Closes M ↔
      ∀ x y, Relation.ReflTransGen (fun a b => t a = t b ∨ b = M.mate a) x y := by
  constructor
  · intro hc x y
    refine Relation.ReflTransGen.mono (fun a b => ?_) x y (hc x y)
    rintro (rfl | rfl)
    · exact Or.inl (h.apply_mate a).symm
    · exact Or.inr rfl
  · intro hc x y
    change AltReach h.matching.mate M.mate x y
    have := hc x y
    induction this with
    | refl => exact AltReach.refl _
    | tail _ hs ih =>
      refine ih.trans ?_
      rcases hs with hs | rfl
      · rcases h.eq_iff.1 hs.symm with rfl | rfl
        · exact AltReach.refl _
        · exact AltReach.left _ _ _
      · exact AltReach.right _ _ _

end Paired

open PerfMatching

variable {S₁ S₂ : Type*} {t₁ : S₁ → U} {t₂ : S₂ → U} {p₁ : S₁} {p₂ : S₂}

/-- The terminal vertices of the family `Z` of Lemma `joining:continue`: the port `q₁` paired
with `p₁` gets the terminal vertex of `p₂`, all other remaining ports keep theirs. -/
structure IsContinuation (t₁ : S₁ → U) (t₂ : S₂ → U) (p₁ : S₁) (p₂ : S₂) (q₁ : S₁)
    (z : LinkPorts p₁ p₂ → U) : Prop where
  at_q : ∀ x : {x // x ≠ p₁}, x.1 = q₁ → z (Sum.inl x) = t₂ p₂
  left : ∀ x : {x // x ≠ p₁}, x.1 ≠ q₁ → z (Sum.inl x) = t₁ x.1
  right : ∀ y : {y // y ≠ p₂}, z (Sum.inr y) = t₂ y.1

/-- In the situation of Lemma `joining:continue`, two remaining ports have the same terminal
vertex in `Z` iff they are equal or paired in the spliced matching. -/
theorem continue_eq_iff (h₁ : Paired t₁) (h₂ : Paired t₂)
    (hu : ∀ s₁ s₂, t₁ s₁ = t₂ s₂ → t₁ s₁ = t₁ p₁) {z : LinkPorts p₁ p₂ → U}
    (hz : IsContinuation t₁ t₂ p₁ p₂ (h₁.matching.mate p₁) z) (s s' : LinkPorts p₁ p₂) :
    z s' = z s ↔ s' = s ∨ s' = (splice p₁ p₂ h₁.matching h₂.matching).mate s := by
  -- the terminal vertex of a port of `S₁` other than `p₁`, `q₁` is not one of `S₂`
  have hsep : ∀ (x : {x // x ≠ p₁}) (y : S₂), x.1 ≠ h₁.matching.mate p₁ → t₁ x.1 ≠ t₂ y := by
    intro x y hx h
    rcases h₁.eq_iff.1 (hu _ _ h) with h' | h'
    · exact x.2 h'
    · exact hx h'
  rcases s with x | y
  · by_cases hx : x.1 = h₁.matching.mate p₁
    · have hx' : h₁.matching.mate x.1 = p₁ := by rw [hx, mate_mate]
      rw [splice_mate_inl_of_eq hx', hz.at_q x hx]
      rcases s' with x' | y'
      · by_cases hx'' : x'.1 = h₁.matching.mate p₁
        · rw [hz.at_q x' hx'']
          exact iff_of_true rfl (Or.inl (congrArg _ (Subtype.ext (hx''.trans hx.symm))))
        · rw [hz.left x' hx'']
          refine iff_of_false (hsep x' p₂ hx'') ?_
          rintro (h | h)
          · exact hx'' (by rw [Sum.inl_injective h, hx])
          · cases h
      · rw [hz.right, h₂.eq_iff]
        simp [y'.2, Subtype.ext_iff]
    · have hx' : h₁.matching.mate x.1 ≠ p₁ := fun h => hx (PerfMatching.mate_eq_iff _ |>.1 h)
      rw [splice_mate_inl_of_ne hx', hz.left x hx]
      rcases s' with x' | y'
      · by_cases hx'' : x'.1 = h₁.matching.mate p₁
        · rw [hz.at_q x' hx'']
          refine iff_of_false (hsep x p₂ hx).symm ?_
          rintro (h | h)
          · exact hx (by rw [← Sum.inl_injective h, hx''])
          · have := congrArg Subtype.val (Sum.inl_injective h)
            exact x.2 (h₁.matching.injective (this.symm.trans hx''))
        · rw [hz.left x' hx'', h₁.eq_iff]
          simp [Subtype.ext_iff]
      · rw [hz.right]
        refine iff_of_false (hsep x y' hx).symm ?_
        rintro (h | h) <;> cases h
  · rw [hz.right]
    by_cases hy : h₂.matching.mate y.1 = p₂
    · have hy' : t₂ y.1 = t₂ p₂ := (h₂.apply_mate y.1).symm.trans (congrArg t₂ hy)
      rw [splice_mate_inr_of_eq hy]
      rcases s' with x' | y'
      · by_cases hx'' : x'.1 = h₁.matching.mate p₁
        · rw [hz.at_q x' hx'']
          exact iff_of_true hy'.symm (Or.inr (congrArg _ (Subtype.ext hx'')))
        · rw [hz.left x' hx'']
          refine iff_of_false (hsep x' _ hx'') ?_
          rintro (h | h)
          · cases h
          · exact hx'' (congrArg Subtype.val (Sum.inl_injective h))
      · rw [hz.right, h₂.eq_iff, hy]
        simp [y'.2, Subtype.ext_iff]
    · rw [splice_mate_inr_of_ne hy]
      rcases s' with x' | y'
      · by_cases hx'' : x'.1 = h₁.matching.mate p₁
        · rw [hz.at_q x' hx'', h₂.eq_iff]
          refine iff_of_false ?_ ?_
          · rintro (h | h)
            · exact y.2 h.symm
            · exact hy h.symm
          · rintro (h | h) <;> cases h
        · rw [hz.left x' hx'']
          refine iff_of_false (hsep x' _ hx'') ?_
          rintro (h | h) <;> cases h
      · rw [hz.right, h₂.eq_iff]
        simp [Subtype.ext_iff]

/-- **Lemma `joining:continue` (i), first part.**  The family `Z` is paired. -/
theorem paired_continue (h₁ : Paired t₁) (h₂ : Paired t₂)
    (hu : ∀ s₁ s₂, t₁ s₁ = t₂ s₂ → t₁ s₁ = t₁ p₁) {z : LinkPorts p₁ p₂ → U}
    (hz : IsContinuation t₁ t₂ p₁ p₂ (h₁.matching.mate p₁) z) : Paired z :=
  Paired.of_matching _ (continue_eq_iff h₁ h₂ hu hz)

/-- **Lemma `joining:continue` (i), the terminal matching.**  The terminal matching of `Z` is
the spliced matching of `A(P)` and `A(Q)`. -/
theorem continue_matching_eq_splice (h₁ : Paired t₁) (h₂ : Paired t₂)
    (hu : ∀ s₁ s₂, t₁ s₁ = t₂ s₂ → t₁ s₁ = t₁ p₁) {z : LinkPorts p₁ p₂ → U}
    (hz : IsContinuation t₁ t₂ p₁ p₂ (h₁.matching.mate p₁) z) (h : Paired z) :
    h.matching = splice p₁ p₂ h₁.matching h₂.matching :=
  h.matching_eq fun s => (continue_eq_iff h₁ h₂ hu hz s _).2 (Or.inr rfl)

/-- **Lemma `joining:continue` (i) (Continuing a path through a link).**  Let `t₁` and `t₂` be
the terminal vertices of two paired families, such that no vertex other than the terminal
vertex of `p₁` is terminal in both.  A perfect matching `M` of the remaining ports is closed by
`A(Z)` iff `M ∪ {{p₁, p₂}}` is closed by `A(P) ∪ A(Q)`. -/
theorem continue_closes_iff (h₁ : Paired t₁) (h₂ : Paired t₂)
    (hu : ∀ s₁ s₂, t₁ s₁ = t₂ s₂ → t₁ s₁ = t₁ p₁) {z : LinkPorts p₁ p₂ → U}
    (hz : IsContinuation t₁ t₂ p₁ p₂ (h₁.matching.mate p₁) z) (h : Paired z)
    {M : PerfMatching (LinkPorts p₁ p₂)} :
    h.matching.Closes M ↔ (h₁.matching.sum h₂.matching).Closes (addLink M) := by
  rw [continue_matching_eq_splice h₁ h₂ hu hz h, splice_closes_iff]

end Eppdc
