module

public import Eppdc.Short.Conn
public import Mathlib.Data.Fintype.Prod

/-!
# Successive halving (Lemma `A2:halving`)

The list `A₁, …, A_{2^r}` of the lemma is described by a binary tree: the node of a segment holds
the three ports `a, b, b'`, where the next pair is `{a, b}` in the first half and `{a, b'}` in the
second half; a leaf is the index of a matching.  The current partial matching is an involution
`β` whose fixed points are the remaining ports.
-/

@[expose] public section

namespace Eppdc.Short

variable {S : Type*}

/-- The binary tree of the segments. -/
inductive HTree (S : Type*) where
  /-- a single matching -/
  | leaf (n : ℕ) : HTree S
  /-- the next pair is `{a, b}` in the first half and `{a, b'}` in the second half -/
  | node (a b b' : S) (l r : HTree S) : HTree S

/-- The indices at the leaves. -/
def HTree.leaves : HTree S → List ℕ
  | .leaf n => [n]
  | .node _ _ _ l r => l.leaves ++ r.leaves

/-- The partial matching `β` with the additional pair `{a, b}`. -/
def addPair [DecidableEq S] (β : S → S) (a b : S) : S → S :=
  fun x => if x = a then b else if x = b then a else β x

/-- The hypotheses of `A2:halving`: at every segment the alternatives `{a, b}` and `{a, b'}`
consist of remaining ports and have exactly one port in common, and at a leaf all pairs of the
partial matching belong to the matching and at most two ports remain. -/
def HTree.Valid [DecidableEq S] (t : ℕ → S → ℕ) : HTree S → (S → S) → Prop
  | .leaf n, β => (∀ x, t n (β x) = t n x) ∧ ∃ c d, ∀ x, β x = x → x = c ∨ x = d
  | .node a b b' l r, β => (β a = a ∧ β b = b ∧ β b' = b' ∧ a ≠ b ∧ a ≠ b' ∧ b ≠ b') ∧
      l.Valid t (addPair β a b) ∧ r.Valid t (addPair β a b')

instance HTree.decidableValid [DecidableEq S] [Fintype S] (t : ℕ → S → ℕ) :
    ∀ (T : HTree S) (β : S → S), Decidable (T.Valid t β)
  | .leaf n, β => inferInstanceAs
      (Decidable ((∀ x, t n (β x) = t n x) ∧ ∃ c d, ∀ x, β x = x → x = c ∨ x = d))
  | .node a b b' l r, β =>
    have := HTree.decidableValid t l (addPair β a b)
    have := HTree.decidableValid t r (addPair β a b')
    inferInstanceAs (Decidable ((β a = a ∧ β b = b ∧ β b' = b' ∧ a ≠ b ∧ a ≠ b' ∧ b ≠ b') ∧
      l.Valid t (addPair β a b) ∧ r.Valid t (addPair β a b')))

theorem addPair_involutive [DecidableEq S] {β : S → S} (hβ : Function.Involutive β) {a b : S}
    (ha : β a = a) (hb : β b = b) : Function.Involutive (addPair β a b) := by
  intro x
  unfold addPair
  by_cases h1 : x = a
  · by_cases h : b = a <;> simp [h1, h]
  by_cases h2 : x = b
  · simp [h2]
  · have h3 : β x ≠ a := fun h => h1 (by rw [← hβ x, h, ha])
    have h4 : β x ≠ b := fun h => h2 (by rw [← hβ x, h, hb])
    simp [h1, h2, h3, h4, hβ x]

/-- One step: a pair of remaining ports in different components is added, and no cycle arises. -/
theorem noCycle_addPair [Finite S] [DecidableEq S] {β : S → S} (hβ : Function.Involutive β)
    (M : PerfMatching S) (hn : ∀ x, ∃ y, β y = y ∧ AltReach M.mate β x y) {a b : S}
    (ha : β a = a) (hb : β b = b) (hab : ¬ AltReach M.mate β a b) :
    ∀ x, ∃ y, addPair β a b y = y ∧ AltReach M.mate (addPair β a b) x y := by
  have hinv := addPair_involutive hβ ha hb
  have hlift : ∀ {x y}, AltReach M.mate β x y → AltReach M.mate (addPair β a b) x y := by
    intro x y h
    refine h.lift id (fun z => AltReach.left _ _ z) fun z => ?_
    by_cases h1 : z = a
    · simp only [id, h1, ha]; exact AltReach.refl _
    by_cases h2 : z = b
    · simp only [id, h2, hb]; exact AltReach.refl _
    · have := AltReach.right M.mate (addPair β a b) z
      simpa [addPair, h1, h2] using this
  obtain ⟨y, hy1, hy2, hy3, -⟩ := exists_partner M.involutive hβ M.mate_ne ha
  obtain ⟨z, hz1, hz2, hz3, -⟩ := exists_partner M.involutive hβ M.mate_ne hb
  have hyb : y ≠ b := fun h => hab (h ▸ hy3)
  have hza : z ≠ a := fun h => hab (AltReach.symm M.involutive hβ (h ▸ hz3))
  intro x
  obtain ⟨w, hw1, hw2⟩ := hn x
  by_cases h1 : w = a
  · exact ⟨y, by simp [addPair, hy1, hyb, hy2], (hlift hw2).trans (h1 ▸ hlift hy3)⟩
  by_cases h2 : w = b
  · exact ⟨z, by simp [addPair, hz1, hza, hz2], (hlift hw2).trans (h2 ▸ hlift hz3)⟩
  · exact ⟨w, by simp [addPair, h1, h2, hw1], hlift hw2⟩

theorem halving_aux [Finite S] [DecidableEq S] {t : ℕ → S → ℕ} (M : PerfMatching S) :
    ∀ (T : HTree S) (β : S → S), Function.Involutive β → T.Valid t β →
      (∀ x, ∃ y, β y = y ∧ AltReach M.mate β x y) →
      ∃ n ∈ T.leaves, ∀ x y, Conn M (t n) x y
  | .leaf n, β, hβ, hv, hn => by
    obtain ⟨h1, c, d, hcd⟩ := hv
    refine ⟨n, by simp [HTree.leaves], ?_⟩
    have hR : ∀ {x y}, AltReach M.mate β x y → Conn M (t n) x y := by
      intro x y h
      refine h.induct (P := fun z => Conn M (t n) x z) (Conn.refl _) (fun a ha => ?_) fun a ha => ?_
      · exact ha.trans (Conn.mate _ _ _)
      · exact ha.trans (Conn.of_eq (h1 a).symm)
    -- any two remaining ports are connected
    have hfree : ∀ u v, β u = u → β v = v → Conn M (t n) u v := by
      intro u v hu hv
      obtain ⟨w, hw1, hw2, hw3, -⟩ := exists_partner M.involutive hβ M.mate_ne hu
      by_cases huv : u = v
      · rw [huv]; exact Conn.refl _
      · have : w = v := by
          rcases hcd u hu with h1 | h1 <;> rcases hcd v hv with h2 | h2 <;>
            rcases hcd w hw2 with h3 | h3
          all_goals
            first
              | exact absurd (h1.trans h2.symm) huv
              | exact absurd (h3.trans h1.symm) hw1
              | exact h3.trans h2.symm
        exact this ▸ hR hw3
    intro x y
    obtain ⟨u, hu, hxu⟩ := hn x
    obtain ⟨v, hv, hyv⟩ := hn y
    exact ((hR hxu).trans (hfree u v hu hv)).trans (hR hyv).symm
  | .node a b b' l r, β, hβ, hv, hn => by
    obtain ⟨⟨ha, hb, hb', hab, hab', hbb⟩, hl, hr⟩ := hv
    by_cases h : AltReach M.mate β a b
    · have h' : ¬ AltReach M.mate β a b' := by
        intro h'
        obtain ⟨y, -, -, -, hu⟩ := exists_partner M.involutive hβ M.mate_ne ha
        exact hbb (((hu b h hb).resolve_left hab.symm).trans
          ((hu b' h' hb').resolve_left hab'.symm).symm)
      obtain ⟨n, hn, hc⟩ := halving_aux M r _ (addPair_involutive hβ ha hb') hr
        (noCycle_addPair hβ M hn ha hb' h')
      exact ⟨n, by simp [HTree.leaves, hn], hc⟩
    · obtain ⟨n, hn, hc⟩ := halving_aux M l _ (addPair_involutive hβ ha hb) hl
        (noCycle_addPair hβ M hn ha hb h)
      exact ⟨n, by simp [HTree.leaves, hn], hc⟩

/-- **Lemma `A2:halving` (Successive halving).**  Every perfect matching `M` is closed by one of
the matchings at the leaves; these are given by the terminal vertices `t n`. -/
theorem halving [Finite S] [DecidableEq S] {t : ℕ → S → ℕ} {T : HTree S} (h : T.Valid t id)
    (M : PerfMatching S) : ∃ n ∈ T.leaves, ∀ x y, Conn M (t n) x y :=
  halving_aux M T id (fun _ => rfl) h fun x => ⟨x, rfl, AltReach.refl _⟩

end Eppdc.Short
