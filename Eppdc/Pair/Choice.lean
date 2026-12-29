module

public import Mathlib.Data.List.Basic
public import Mathlib.Tactic.Tauto

/-!
# The choice between pairings

The combinatorial part of the proof of Lemma `lem:pair`: for an exterior matching, given by the
relation `m` "is the partner of", one of the rows of the tables has the property that no pair of
`M` belongs to `B(𝒲)` and some pair of `M` has exactly one port in `S(𝒲)`.
-/

@[expose] public section

namespace Eppdc.Pair

set_option linter.unusedVariables false

variable {α : Type*} {m : α → α → Prop}

/-- The relation "is the partner of" of a matching. -/
structure MateRel (m : α → α → Prop) : Prop where
  symm : ∀ {x y}, m x y → m y x
  unique : ∀ {x y z}, m x y → m x z → y = z
  ne : ∀ {x y}, m x y → x ≠ y

/-- The set of ports `S` is open: some pair of `M` has exactly one port in `S`. -/
def IsOpen (m : α → α → Prop) (S : List α) : Prop := ∃ s ∈ S, ∃ t, t ∉ S ∧ m s t

/-- The hypotheses of Lemma `pair:combine` (ii) for a scheme with the pairs `x₁x₂` and `x₃x₄` of
`B(𝒲)`. -/
def Good (m : α → α → Prop) (x₁ x₂ x₃ x₄ : α) : Prop :=
  ¬ m x₁ x₂ ∧ ¬ m x₃ x₄ ∧ IsOpen m [x₁, x₂, x₃, x₄]

theorem IsOpen.congr {S S' : List α} (h : IsOpen m S) (e : ∀ x, x ∈ S ↔ x ∈ S') : IsOpen m S' := by
  obtain ⟨s, hs, t, ht, hm⟩ := h
  exact ⟨s, (e s).1 hs, t, fun h => ht ((e t).2 h), hm⟩

/-- The choice between two pairings. -/
theorem choice (hm : MateRel m) {x y z w : α} (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w)
    (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w) (h : IsOpen m [x, y, z, w]) :
    Good m x y z w ∨ Good m x z y w := by
  have h' : IsOpen m [x, z, y, w] := h.congr fun v => by simp; tauto
  by_cases h1 : m x y
  · exact Or.inr ⟨fun h2 => hyz (hm.unique h1 h2), fun h2 => hxw (hm.unique (hm.symm h1) h2), h'⟩
  · by_cases h3 : m z w
    · exact Or.inr ⟨fun h2 => hxw (hm.unique (hm.symm h2) h3),
        fun h2 => hyz (hm.unique (hm.symm h2) (hm.symm h3)), h'⟩
    · exact Or.inl ⟨h1, h3, h⟩

theorem mem_of_not_isOpen {S : List α} (h : ¬ IsOpen m S) {s t : α} (hs : s ∈ S) (hst : m s t) :
    t ∈ S := by
  by_contra ht
  exact h ⟨s, hs, t, ht, hst⟩

/-- Situation (i), last contact exclusive to `a`. -/
theorem choice_A (hm : MateRel m) {A B C F I : α} (hF : ∃ t, m F t)
    (hAB : A ≠ B) (hAC : A ≠ C) (hAF : A ≠ F) (hAI : A ≠ I) (hBC : B ≠ C) (hBF : B ≠ F)
    (hBI : B ≠ I) (hCF : C ≠ F) (hCI : C ≠ I) (hFI : F ≠ I) :
    Good m C A I B ∨ Good m C I A B ∨ Good m F A I B ∨ Good m F I A B := by
  by_cases h : IsOpen m [C, A, I, B]
  · rcases choice hm hAC.symm hCI hBC.symm hAI hAB hBI.symm h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · obtain ⟨t, ht⟩ := hF
    have ht' : t ∉ [C, A, I, B] := fun h' => by
      have := mem_of_not_isOpen h h' (hm.symm ht)
      simp [hCF.symm, hAF.symm, hFI, hBF.symm] at this
    have hop : IsOpen m [F, A, I, B] := ⟨F, by simp, t, by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at ht' ⊢
      exact ⟨(hm.ne ht).symm, ht'.2⟩, ht⟩
    exact Or.inr (Or.inr (choice hm hAF.symm hFI hBF.symm hAI hAB hBI.symm hop))

/-- Situation (i), last contact exclusive to `b`. -/
theorem choice_B (hm : MateRel m) {A B C F I : α} (hF : ∃ t, m F t) (hC : ∃ t, m C t)
    (hAB : A ≠ B) (hAC : A ≠ C) (hAF : A ≠ F) (hAI : A ≠ I) (hBC : B ≠ C) (hBF : B ≠ F)
    (hBI : B ≠ I) (hCF : C ≠ F) (hCI : C ≠ I) (hFI : F ≠ I) :
    Good m I A C B ∨ Good m I C A B ∨ Good m I A F B ∨ (m A I ∧ m B C ∧ Good m F A I B) := by
  by_cases h : IsOpen m [I, A, C, B]
  · rcases choice hm hAI.symm hCI.symm hBI.symm hAC hAB hBC.symm h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · obtain ⟨t, ht⟩ := hF
    have ht' : t ∉ [I, A, C, B] := fun h' => by
      have := mem_of_not_isOpen h h' (hm.symm ht)
      simp [hCF.symm, hAF.symm, hFI, hBF.symm] at this
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at ht'
    have hFB : ¬ m F B := fun h' => ht'.2.2.2 (hm.unique ht h')
    have hFA : ¬ m F A := fun h' => ht'.2.1 (hm.unique ht h')
    by_cases hIA : m I A
    · obtain ⟨u, hu⟩ := hC
      have hu' := mem_of_not_isOpen h (s := C) (by simp) hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu'
      have hCB : m C B := by
        rcases hu' with rfl | rfl | rfl | rfl
        · exact absurd (hm.unique hIA (hm.symm hu)) hAC
        · exact absurd (hm.unique (hm.symm hIA) (hm.symm hu)) hCI.symm
        · exact absurd rfl (hm.ne hu)
        · exact hu
      refine Or.inr (Or.inr (Or.inr ⟨hm.symm hIA, hm.symm hCB, hFA,
        fun h' => hAB (hm.unique hIA h'), F, by simp, t, ?_, ht⟩))
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨(hm.ne ht).symm, ht'.2.1, ht'.1, ht'.2.2.2⟩
    · refine Or.inr (Or.inr (Or.inl ⟨hIA, hFB, F, by simp, t, ?_, ht⟩))
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨ht'.1, ht'.2.1, (hm.ne ht).symm, ht'.2.2.2⟩

/-- The last rows `B₅` and `C₄`: the pairs `AI` and `BC` belong to `M`. -/
theorem choice_last (hm : MateRel m) {A B C F I : α} (h1 : m A I) (h2 : m B C)
    (hAB : A ≠ B) (hAC : A ≠ C) (hAF : A ≠ F) (hCF : C ≠ F) (hCI : C ≠ I) :
    Good m I F A B ∧ Good m F I A B := by
  have hBI : B ≠ I := fun e => hAC (hm.unique (hm.symm h1) (e ▸ h2))
  have hop : IsOpen m [I, F, A, B] := ⟨B, by simp, C, by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨hCI, hCF, hAC.symm, (hm.ne h2).symm⟩, h2⟩
  have hA : ¬ m A B := fun h => hBI (hm.unique h h1)
  exact ⟨⟨fun h => hAF (hm.unique (hm.symm h1) h), hA, hop⟩,
    ⟨fun h => hAF (hm.unique (hm.symm h1) (hm.symm h)), hA, hop.congr fun v => by simp; tauto⟩⟩

/-- Situation (ii); `P` and `H` are the starts of the waiting words after `h`. -/
theorem choice_C (hm : MateRel m) {A B H P I : α} (hP : ∃ t, m P t) (hH : ∃ t, m H t)
    (hAB : A ≠ B) (hAH : A ≠ H) (hAP : A ≠ P) (hAI : A ≠ I) (hBH : B ≠ H) (hBP : B ≠ P)
    (hBI : B ≠ I) (hHP : H ≠ P) (hHI : H ≠ I) (hPI : P ≠ I) :
    Good m H I A B ∨ Good m H A I B ∨ Good m I A P B ∨ (m A I ∧ m B H) := by
  by_cases h : IsOpen m [H, I, A, B]
  · rcases choice hm hHI hAH.symm hBH.symm hAI.symm hBI.symm hAB h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · rcases choice_B hm hP hH hAB hAH hAP hAI hBH hBP hBI hHP hHI hPI with h' | h' | h' | h'
    · exact absurd (h'.2.2.congr fun v => by simp; tauto) h
    · exact absurd (h'.2.2.congr fun v => by simp; tauto) h
    · exact Or.inr (Or.inr (Or.inl h'))
    · exact Or.inr (Or.inr (Or.inr ⟨h'.1, h'.2.1⟩))

end Eppdc.Pair
