module

public import Eppdc.Compute.Check

/-!
# The checker for systems written as explicit words

The encoding of a system by a number in `Eppdc.Compute.Checker` uses the digit `7` as a separator,
so it is limited to six vertices.  Here a certificate is a pair `(A, ws)`, where `ws` is the list of
the words of the starts `0⁻, 0⁺, 1⁻, 1⁺, …` and `A` is the terminal matching in the encoding of
`Eppdc.Compute.Checker`.  The tests `wordsB`, `mateB` and `flexAllB` of the checker are used
without a change.
-/

@[expose] public section

namespace Eppdc.Small

open Eppdc Compute

/-- The test for a system given by its words, together with its terminal matching. -/
def sysWordsB (n c : ℕ) (x : ℕ × List (List ℕ)) : Bool :=
  cond (wordsB n c [] x.2) (mateB (portsFrom (Nat.mul 2 n) 0) x.1 (x.2.map lastMask)) false

/-- All members of the list are systems with the given terminal matchings, and every perfect
matching of the starts is closed by one of them; `n = k + 3`. -/
def checkWords (k c : ℕ) (L : List (ℕ × List (List ℕ))) : Bool :=
  cond (L.all (sysWordsB (Nat.add k 3) c)) (flexAllB k (L.map Prod.fst)) false

/-- The system given by a list of words. -/
def sysOfWords (ws : List (List ℕ)) (s : Start ℕ) : List ℕ := ws.getD (startNum s) []

/-- Soundness of `sysWordsB`; the proof is that of `Compute.sysB_sound`. -/
theorem sysWordsB_sound {n c A : ℕ} {ws : List (List ℕ)} (h : sysWordsB n c (A, ws) = true) :
    IsSystem (natGraph n c) (sysOfWords ws) ∧ Encodes n A (sysOfWords ws) := by
  unfold sysWordsB at h
  rw [cond_false_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨w1, w2, w3⟩ := wordsB_sound h1
  have key : ∀ p ∈ portsFrom (2 * n) 0, get A p ∈ portsFrom (2 * n) 0 ∧ get A (get A p) = p ∧
      get A p ≠ p ∧ (ws.map lastMask).getD (get A p >>> 3) 0 =
        (ws.map lastMask).getD (p >>> 3) 0 := by
    intro p hp
    have h3 := List.all_eq_true.1 h2 p hp
    rw [cond_false_eq_true, cond_false_eq_true] at h3
    obtain ⟨a1, a2, a3⟩ := h3
    obtain ⟨q, hq, hq'⟩ := List.any_eq_true.1 a1
    refine ⟨Nat.eq_of_beq_eq_true hq' ▸ hq, Nat.eq_of_beq_eq_true a2, ?_, ?_⟩
    · intro h
      dsimp only at a3
      rw [h, Nat.beq_refl] at a3
      exact absurd a3 (by simp)
    · dsimp only at a3
      cases h : Nat.beq (get A p) p with
      | true => rw [h] at a3; exact absurd a3 (by simp)
      | false => rw [h] at a3; exact Nat.eq_of_beq_eq_true a3
  refine ⟨isSystem_of_nil w1,
    fun p hp => ⟨(key p hp).1, (key p hp).2.1, (key p hp).2.2.1⟩, fun s hs => ?_⟩
  obtain ⟨k1, -, -, k4⟩ := key (portOf s) (mem_ports.2 ⟨s, hs, rfl⟩)
  obtain ⟨t, ht, hpt⟩ := mem_ports.1 k1
  have shift : ∀ s : Start ℕ, portOf s >>> 3 = startNum s := fun s => by
    rw [Nat.shiftRight_eq_div_pow, portOf]; omega
  have look : ∀ s : Start ℕ, s.1 < n → ∃ v, (sysOfWords ws s).getLast? = some v ∧
      (ws.map lastMask).getD (startNum s) 0 = Nat.shiftLeft 1 v := by
    intro s hs
    obtain ⟨v, hv⟩ := w3 s (OGraph.mem_starts.2 (Finset.mem_range.2 hs))
    refine ⟨v, hv, ?_⟩
    rw [← lastMask_eq hv]
    exact List.getD_map (f := lastMask) (d := []) (l := ws) (n := startNum s)
  rw [hpt, startOf_portOf]
  rw [hpt, shift, shift] at k4
  obtain ⟨v, v1, v2⟩ := look s hs
  obtain ⟨w, x1, x2⟩ := look t ht
  rw [v2, x2] at k4
  rw [v1, x1, shiftLeft_one_inj k4]

/-- **Soundness of `checkWords`.** -/
theorem checkWords_sound {k c : ℕ} (hk : k ≤ 13) {L : List (ℕ × List (List ℕ))}
    (h : checkWords k c L = true) : IsFlexible (natGraph (k + 3) c) := by
  unfold checkWords at h
  rw [cond_false_eq_true] at h
  have hs := fun x hx => sysWordsB_sound (List.all_eq_true.1 h.1 x hx)
  intro M
  have hports : portsFrom (2 * (k + 3)) 0 = 0 :: portsFrom (2 * k + 5) 1 := by
    rw [show 2 * (k + 3) = 2 * k + 5 + 1 by omega]; rfl
  obtain ⟨A, hA, hc⟩ := flexB_sound k 0 (portsFrom (2 * k + 5) 1) (L.map Prod.fst)
    portsFrom_length (hports ▸ portsFrom_nodup)
    (hports ▸ fun p hp => isPort_of_mem (by omega) hp)
    (fun A hA => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hA
      exact hports ▸ (hs x hx).2.1) h.2 (matchFun M) (hports ▸ goodOn_matchFun M)
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hA
  exact ⟨_, (hs x hx).1, sysCloses_of_closesOn (hs x hx).2 M (hports ▸ hc)⟩

/-- `checkWords` for a graph on `Fin (k + 3)` in the natural order. -/
theorem checkWords_fin {k c : ℕ} (hk : k ≤ 13) {G : SimpleGraph (Fin (k + 3))} (hG : IsMask G c)
    {L : List (ℕ × List (List ℕ))} (h : checkWords k c L = true) : IsFlexible (finOGraph G) :=
  (natFinIso hG).isFlexible_mp (checkWords_sound hk h)

end Eppdc.Small
