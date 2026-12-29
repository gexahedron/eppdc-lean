module

public import Eppdc.Large.Assemble

/-!
# The assembly lemma: exchanges (Lemma `A1:assemble`, second half)
-/

@[expose] public section

namespace Eppdc.Large

open Finset

variable {m ℓ : ℤ} {𝓑 𝓑' : Set (ℤ → List ℤ)} {I I' : ℤ → ℤ → ℤ} {hL hR β β' : ℤ → List ℤ}
  {Q ε : ℤ → Bool} {D : OGraph ℤ}

theorem asmWord_left (i : ℤ) :
    asmWord m ℓ β β' hL hR Q ε (i, false) = leftWord ℓ β hL Q ε i := rfl

theorem asmWord_right (i : ℤ) : asmWord m ℓ β β' hL hR Q ε (i, true) =
    (rightWord m β' hR Q ε (m - i)).map (m - ·) := rfl

/-- An exchange in the left boundary is an exchange of the assembled families. -/
theorem sysExch_left (hD : D.verts = Icc 0 m) (hm : 2 * ℓ ≤ m) (hβ' : β' ∈ 𝓑')
    {u w : ℤ} (h : BExch ℓ 𝓑 β u w) :
    SysExch D (asmSet m ℓ 𝓑 𝓑' hL hR Q) (asmWord m ℓ β β' hL hR Q ε) u w := by
  obtain ⟨hne, γ, hγ, a, ha, b, hb, h1, h2, h3, h4, h5⟩ := h
  have hw : ∀ (β : ℤ → List ℤ) i, i < 2 * ℓ → asmWord m ℓ β β' hL hR Q ε (i, false) = β i :=
    fun β i hi => by rw [asmWord_left, leftWord, ite_eq_left hi]
  refine ⟨hne, asmWord m ℓ γ β' hL hR Q ε, ⟨γ, hγ, β', hβ', ε, rfl⟩, (a, false), ?_, (b, false), ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [OGraph.mem_starts, hD, mem_Icc]; dsimp only; omega
  · rw [OGraph.mem_starts, hD, mem_Icc]; dsimp only; omega
  · rw [hw _ _ ha.2, h1]
  · rw [hw _ _ hb.2, h2]
  · rw [hw _ _ ha.2, h3]
  · rw [hw _ _ hb.2, h4]
  · rintro ⟨i, _ | _⟩ hs hsa hsb
    · rw [OGraph.mem_starts, hD, mem_Icc] at hs
      by_cases hi : i < 2 * ℓ
      · rw [hw _ _ hi, hw _ _ hi]
        exact h5 i hs.1 hi (fun e => hsa (by rw [e])) fun e => hsb (by rw [e])
      · rw [asmWord_left, asmWord_left, leftWord, leftWord, ite_eq_right hi, ite_eq_right hi]
    · rfl

/-- An exchange in the right boundary is an exchange of the assembled families. -/
theorem sysExch_right (hD : D.verts = Icc 0 m) (hm : 10 ≤ m) (hβ : β ∈ 𝓑)
    {u w : ℤ} (h : BExch 5 𝓑' β' u w) :
    SysExch D (asmSet m ℓ 𝓑 𝓑' hL hR Q) (asmWord m ℓ β β' hL hR Q ε) (m - u) (m - w) := by
  obtain ⟨hne, γ, hγ, a, ha, b, hb, h1, h2, h3, h4, h5⟩ := h
  have hw : ∀ (β' : ℤ → List ℤ) i, i < 10 → asmWord m ℓ β β' hL hR Q ε (m - i, true) =
      (β' i).map (m - ·) :=
    fun β i hi => by rw [asmWord_right, sub_sub_cancel, rightWord, ite_eq_left hi]
  refine ⟨by omega, asmWord m ℓ β γ hL hR Q ε, ⟨β, hβ, γ, hγ, ε, rfl⟩, (m - a, true), ?_,
    (m - b, true), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [OGraph.mem_starts, hD, mem_Icc]; dsimp only; omega
  · rw [OGraph.mem_starts, hD, mem_Icc]; dsimp only; omega
  · rw [hw _ _ (by omega), List.getLast?_map, h1]; rfl
  · rw [hw _ _ (by omega), List.getLast?_map, h2]; rfl
  · rw [hw _ _ (by omega), List.getLast?_map, h3]; rfl
  · rw [hw _ _ (by omega), List.getLast?_map, h4]; rfl
  · rintro ⟨i, _ | _⟩ hs hsa hsb
    · rfl
    · rw [OGraph.mem_starts, hD, mem_Icc] at hs
      dsimp only at hs
      obtain ⟨j, rfl⟩ : ∃ j, i = m - j := ⟨m - i, by omega⟩
      by_cases hi : j < 10
      · rw [hw _ _ hi, hw _ _ hi, List.getLast?_map, List.getLast?_map]
        rw [h5 j (by omega) (by omega) (fun e => hsa (by rw [e])) fun e => hsb (by rw [e])]
      · rw [asmWord_right, asmWord_right, sub_sub_cancel, rightWord, rightWord, ite_eq_right hi,
          ite_eq_right hi]

theorem dir_even {i : ℤ} (h : i % 2 = 0) (b : Bool) : dir i b = b := by simp [dir, h]

theorem dir_odd {i : ℤ} (h : i % 2 = 1) (b : Bool) : dir i b = !b := by simp [dir, h]

/-- Interchanging the two tails with centre `k` is an exchange between `k - 1` and `k + 1`. -/
theorem sysExch_centre (hD : D.verts = Icc 0 m) (hℓ : 5 ≤ ℓ) (hβ : β ∈ 𝓑)
    (hβ' : β' ∈ 𝓑') {k : ℤ} (h1 : ℓ ≤ k) (h2 : k ≤ m - 5) :
    SysExch D (asmSet m ℓ 𝓑 𝓑' hL hR Q) (asmWord m ℓ β β' hL hR Q ε) (k - 1) (k + 1) := by
  -- the start whose tail has the direction `ε k` and the start with the opposite direction
  obtain ⟨a, ha, haw, ha1, ha2⟩ : ∃ a ∈ D.starts, (∀ ε : ℤ → Bool,
      (asmWord m ℓ β β' hL hR Q ε a).getLast? = some (if ε k then k + 1 else k - 1)) ∧
      (2 * k ≤ m → a = (2 * k, false)) ∧ (m < 2 * k → a = (2 * k - m - 1, true)) := by
    by_cases h : 2 * k ≤ m
    · refine ⟨(2 * k, false), ?_, fun ε => ?_, fun _ => rfl, fun h' => absurd h (by omega)⟩
      · rw [OGraph.mem_starts, hD, mem_Icc]; dsimp only; omega
      · rw [asmWord_left, leftWord, ite_eq_right (by omega), getLast?_append_tl,
          show 2 * k / 2 = k by omega, dir_even (by omega)]
    · refine ⟨(2 * k - m - 1, true), ?_, fun ε => ?_, fun h' => absurd h' h, fun _ => rfl⟩
      · rw [OGraph.mem_starts, hD, mem_Icc]; dsimp only; omega
      · rw [asmWord_right, rightWord, ite_eq_right (by omega), List.getLast?_map, getLast?_append_tl,
          show (m - (2 * k - m - 1)) / 2 = m - k by omega, sub_sub_cancel, dir_odd (by omega)]
        cases ε k <;> simp <;> omega
  obtain ⟨b, hb, hbw, hb1, hb2⟩ : ∃ b ∈ D.starts, (∀ ε : ℤ → Bool,
      (asmWord m ℓ β β' hL hR Q ε b).getLast? = some (if ε k then k - 1 else k + 1)) ∧
      (2 * k + 1 ≤ m → b = (2 * k + 1, false)) ∧ (m < 2 * k + 1 → b = (2 * k - m, true)) := by
    by_cases h : 2 * k + 1 ≤ m
    · refine ⟨(2 * k + 1, false), ?_, fun ε => ?_, fun _ => rfl, fun h' => absurd h (by omega)⟩
      · rw [OGraph.mem_starts, hD, mem_Icc]; dsimp only; omega
      · rw [asmWord_left, leftWord, ite_eq_right (by omega), getLast?_append_tl,
          show (2 * k + 1) / 2 = k by omega, dir_odd (by omega)]
        cases ε k <;> simp
    · refine ⟨(2 * k - m, true), ?_, fun ε => ?_, fun h' => absurd h' h, fun _ => rfl⟩
      · rw [OGraph.mem_starts, hD, mem_Icc]; dsimp only; omega
      · rw [asmWord_right, rightWord, ite_eq_right (by omega), List.getLast?_map, getLast?_append_tl,
          show (m - (2 * k - m)) / 2 = m - k by omega, sub_sub_cancel, dir_even (by omega)]
        cases ε k <;> simp <;> omega
  let ε' : ℤ → Bool := fun j => if j = k then !ε k else ε j
  have hε' : ε' k = !ε k := by simp [ε']
  have hother : ∀ s ∈ D.starts, s ≠ a → s ≠ b →
      asmWord m ℓ β β' hL hR Q ε' s = asmWord m ℓ β β' hL hR Q ε s := by
    rintro ⟨i, _ | _⟩ hs hsa hsb
    all_goals rw [OGraph.mem_starts, hD, mem_Icc] at hs; dsimp only at hs
    · rw [asmWord_left, asmWord_left, leftWord, leftWord]
      by_cases hi : i < 2 * ℓ
      · rw [ite_eq_left hi, ite_eq_left hi]
      · have hk : i / 2 ≠ k := by
          intro hk
          rcases (by omega : i = 2 * k ∨ i = 2 * k + 1) with rfl | rfl
          · exact hsa (ha1 (by omega)).symm
          · exact hsb (hb1 (by omega)).symm
        simp only [ε', ite_eq_right hk]
    · rw [asmWord_right, asmWord_right, rightWord, rightWord]
      by_cases hi : m - i < 10
      · rw [ite_eq_left hi, ite_eq_left hi]
      · have hk : m - (m - i) / 2 ≠ k := by
          intro hk
          rcases (by omega : i = 2 * k - m ∨ i = 2 * k - m - 1) with rfl | rfl
          · exact hsb (hb2 (by omega)).symm
          · exact hsa (ha2 (by omega)).symm
        simp only [ε', ite_eq_right hk]
  have hmem : asmWord m ℓ β β' hL hR Q ε' ∈ asmSet m ℓ 𝓑 𝓑' hL hR Q :=
    ⟨β, hβ, β', hβ', ε', rfl⟩
  cases hk : ε k
  · refine ⟨by omega, _, hmem, a, ha, b, hb, ?_, ?_, ?_, ?_, fun s hs h3 h4 => ?_⟩
    · rw [haw, hk]; rfl
    · rw [hbw, hk]; rfl
    · rw [haw, hε', hk]; rfl
    · rw [hbw, hε', hk]; rfl
    · rw [hother s hs h3 h4]
  · refine ⟨by omega, _, hmem, b, hb, a, ha, ?_, ?_, ?_, ?_, fun s hs h3 h4 => ?_⟩
    · rw [hbw, hk]; rfl
    · rw [haw, hk]; rfl
    · rw [hbw, hε', hk]; rfl
    · rw [haw, hε', hk]; rfl
    · rw [hother s hs h4 h3]

theorem BExch.symm {ℓ : ℤ} {β : ℤ → List ℤ} {u w : ℤ} (h : BExch ℓ 𝓑 β u w) : BExch ℓ 𝓑 β w u := by
  obtain ⟨hne, γ, hγ, a, ha, b, hb, h1, h2, h3, h4, h5⟩ := h
  exact ⟨hne.symm, γ, hγ, b, hb, a, ha, h2, h1, h4, h3, fun i h6 h7 h8 h9 => h5 i h6 h7 h9 h8⟩

theorem SysExch.symm {V : Type*} [DecidableEq V] {D : OGraph V} {𝔖 : Set (Start V → List V)}
    {σ : Start V → List V} {u w : V} (h : SysExch D 𝔖 σ u w) : SysExch D 𝔖 σ w u := by
  obtain ⟨hne, γ, hγ, a, ha, b, hb, h1, h2, h3, h4, h5⟩ := h
  exact ⟨hne.symm, γ, hγ, b, hb, a, ha, h2, h1, h4, h3, fun i h6 h7 h8 => h5 i h6 h8 h7⟩

theorem rtg_symm {α : Type*} {r : α → α → Prop} (hr : ∀ a b, r a b → r b a) {a b : α}
    (h : Relation.ReflTransGen r a b) : Relation.ReflTransGen r b a := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact (Relation.ReflTransGen.single (hr _ _ h)).trans ih

/-- **Lemma `A1:assemble` (Assembly).**  Two boundaries (the left one of size `ℓ`, the right one of
size `5`, given before reflection), heads `hL i` at `i⁻` for `2ℓ ≤ i ≤ m` and heads `hR i` at `i⁻`
for `10 ≤ i ≤ m`, the latter to be reflected, and a set `Q` of centres with short tails.  If the
common inventory is twice the edge sum of `D`, then the assembled families form a flexible set of
systems on `D`.  For the left boundary the weak form of the connectedness condition suffices. -/
theorem flexibleSet_asmSet (hD : D.verts = Icc 0 m) (hr : ∀ v, D.rank v = v)
    (hB : IsWeakBoundary ℓ 𝓑 I) (hB' : IsBoundary 5 𝓑' I')
    (hℓ : ℓ = 5 ∨ ℓ = 6) (hm : 2 * ℓ ≤ m)
    (hHL : ∀ i, 2 * ℓ ≤ i → i ≤ m → IsHead i (i / 2) (hL i))
    (hHR : ∀ i, 10 ≤ i → i ≤ m → IsHead i (i / 2) (hR i))
    (hinv : ∀ x y, 0 ≤ x → x < y → y ≤ m →
      (D.graph.Adj x y → asmInv m ℓ I I' hL hR Q x y = 2) ∧
      (¬ D.graph.Adj x y → asmInv m ℓ I I' hL hR Q x y = 0)) :
    FlexibleSet D (asmSet m ℓ 𝓑 𝓑' hL hR Q) := by
  have hℓ5 : 5 ≤ ℓ := by omega
  refine flexibleSet_of_exchange ?_ ?_ ?_
  · obtain ⟨β, hβ⟩ := hB.nonempty
    obtain ⟨β', hβ'⟩ := hB'.nonempty
    exact ⟨_, β, hβ, β', hβ', fun _ => true, rfl⟩
  · rintro _ ⟨β, hβ, β', hβ', ε, rfl⟩
    exact isSystem_asmWord hD hr hB hB'.toIsWeakBoundary hβ hβ' hℓ5 hm hHL hHR hinv
  · rintro _ ⟨β, hβ, β', hβ', ε, rfl⟩
    set R := Relation.ReflTransGen (SysExch D (asmSet m ℓ 𝓑 𝓑' hL hR Q)
      (asmWord m ℓ β β' hL hR Q ε)) with hR'
    have hs : ∀ u w, R u w → R w u := fun u w h => rtg_symm (fun _ _ h => h.symm) h
    have c1 : ∀ u, 0 ≤ u → u ≤ ℓ → u ≠ ℓ - 1 → R u ℓ := fun u h1 h2 h3 =>
      (hB.conn β hβ u ℓ ⟨h1, h2, h3⟩ (by omega)).lift id fun a b h =>
        sysExch_left hD hm hβ' h
    have c2 : ∀ u, m - 5 ≤ u → u ≤ m → R u (m - 5) := fun u h1 h2 => by
      have h3 : R (m - (m - u)) (m - 5) :=
        (hB'.conn_all β' hβ' (m - u) 5 (by omega) (by omega)).lift (fun v => m - v)
          (p := SysExch D (asmSet m ℓ 𝓑 𝓑' hL hR Q) (asmWord m ℓ β β' hL hR Q ε)) fun a b h =>
          sysExch_right hD (by omega) hβ h
      rwa [sub_sub_cancel] at h3
    have c3 : ∀ k, ℓ ≤ k → k ≤ m - 5 → R (k - 1) (k + 1) := fun k h1 h2 =>
      .single (sysExch_centre hD hℓ5 hβ hβ' h1 h2)
    -- everything from `ℓ - 1` on is connected with `m - 5`
    have c4 : ∀ n : ℕ, ∀ u, u = m - 5 - n → ℓ - 1 ≤ u → R u (m - 5) := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro u hu hℓu
        by_cases hn : n < 1
        · exact c2 u (by omega) (by omega)
        · have h1 := c3 (u + 1) (by omega) (by omega)
          rw [show u + 1 - 1 = u by ring, show u + 1 + 1 = u + 2 by ring] at h1
          by_cases hn2 : n < 2
          · exact h1.trans (c2 _ (by omega) (by omega))
          · exact h1.trans (ih (n - 2) (by omega) _ (by omega) (by omega))
    have c5 : ∀ u, 0 ≤ u → u ≤ m → R u (m - 5) := by
      intro u h1 h2
      by_cases h3 : m - 5 ≤ u
      · exact c2 u h3 h2
      · by_cases h4 : ℓ - 1 ≤ u
        · exact c4 (m - 5 - u).toNat u (by omega) h4
        · exact (c1 u h1 (by omega) (by omega)).trans (c4 (m - 5 - ℓ).toNat ℓ (by omega) (by omega))
    intro u hu w hw
    rw [hD, mem_Icc] at hu hw
    exact (c5 u hu.1 hu.2).trans (hs _ _ (c5 w hw.1 hw.2))

end Eppdc.Large
