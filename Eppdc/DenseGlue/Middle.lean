module

public import Eppdc.DenseGlue.Cast

/-!
# The parts of an assembled family of the first appendix on `ℕ`

* `headF`, `centreF`: the heads and their centres; `rightF`, `invF`: the reflected right boundary and
  its inventory.
* `middlePart`: these data satisfy `Double.MiddlePart`.
* `total_eq`: their inventory, together with that of a left boundary, is `Large.asmInv`.
* `inv_of_asmInv`: the inventory identities for a graph on `{0, …, m}`.
-/

@[expose] public section

namespace Eppdc.DenseGlue

open Finset

/-- The heads: `hL j` at `j⁻` and the reflection of `hR (m - j)` at `j⁺`. -/
def headF (m : ℕ) (hL hR : ℤ → List ℤ) (s : Start ℕ) : List ℕ :=
  if s.2 then refN m (hR ((m : ℤ) - s.1)) else toN (hL s.1)

/-- The centres of the heads. -/
def centreF (m : ℕ) (s : Start ℕ) : ℕ := if s.2 then m - (m - s.1) / 2 else s.1 / 2

/-- The reflected right boundary. -/
def rightF (m : ℕ) (𝓑 : Set (ℤ → List ℤ)) : Set (Start ℕ → List ℕ) :=
  {β | ∃ β' ∈ 𝓑, β = fun s => refN m (β' ((m : ℤ) - s.1))}

/-- The inventory of the reflected right boundary. -/
def invF (m : ℕ) (I : ℤ → ℤ → ℤ) (u v : ℕ) : ℕ :=
  if u ≠ v ∧ u ≤ m ∧ v ≤ m then
    (I ((m : ℤ) - (max u v : ℕ)) ((m : ℤ) - (min u v : ℕ))).toNat else 0

variable {ℓ m : ℕ} {hL hR : ℤ → List ℤ} {𝓑 : Set (ℤ → List ℤ)} {I I' : ℤ → ℤ → ℤ}

@[simp] theorem headF_false (j : ℕ) : headF m hL hR (j, false) = toN (hL j) := rfl
@[simp] theorem headF_true (j : ℕ) : headF m hL hR (j, true) = refN m (hR ((m : ℤ) - j)) := rfl
@[simp] theorem centreF_false (j : ℕ) : centreF m (j, false) = j / 2 := rfl
@[simp] theorem centreF_true (j : ℕ) : centreF m (j, true) = m - (m - j) / 2 := rfl

/-! ### Sums over starts -/

theorem sum_rightStarts (hm : 10 ≤ m) (f : ℕ → ℤ) (g : ℤ → ℤ)
    (h : ∀ j : ℕ, j ≤ m → f j = g ((m : ℤ) - j)) :
    ∑ s ∈ Double.rightStarts m, f s.1 = ∑ i ∈ Ico (0 : ℤ) (2 * 5), g i := by
  refine sum_nbij' (fun s => (m : ℤ) - s.1) (fun i => (((m : ℤ) - i).toNat, true)) ?_ ?_ ?_ ?_ ?_
  · intro s hs
    have := Double.mem_rightStarts.1 hs
    rw [mem_Ico]; omega
  · intro i hi
    have := mem_Ico.1 hi
    exact Double.mem_rightStarts.2 ⟨by dsimp only; omega, rfl, by dsimp only; omega⟩
  · rintro ⟨j, ε⟩ hs
    have := Double.mem_rightStarts.1 hs
    refine Prod.ext ?_ this.2.1.symm
    dsimp only at this ⊢; omega
  · intro i hi
    have := mem_Ico.1 hi
    dsimp only; omega
  · intro s hs
    exact h _ (Double.mem_rightStarts.1 hs).1

theorem sum_middleStarts (f : Start ℕ → ℤ) (g g' : ℤ → ℤ)
    (h : ∀ j : ℕ, 2 * ℓ ≤ j → j ≤ m → f (j, false) = g j)
    (h' : ∀ j : ℕ, j + 10 ≤ m → f (j, true) = g' ((m : ℤ) - j)) :
    ∑ s ∈ Double.middleStarts ℓ m, f s =
      ∑ i ∈ Icc (2 * (ℓ : ℤ)) m, g i + ∑ i ∈ Icc (10 : ℤ) m, g' i := by
  rw [← sum_filter_add_sum_filter_not (Double.middleStarts ℓ m) (fun s => s.2 = false)]
  congr 1
  · refine sum_nbij' (fun s => (s.1 : ℤ)) (fun i => (i.toNat, false)) ?_ ?_ ?_ ?_ ?_
    · intro s hs
      obtain ⟨h1, h2⟩ := mem_filter.1 hs
      have := Double.mem_middleStarts.1 h1
      rw [h2] at this
      simp only [Bool.false_eq_true, false_and, true_and, false_or] at this
      rw [mem_Icc]; omega
    · intro i hi
      have := mem_Icc.1 hi
      exact mem_filter.2 ⟨Double.mem_middleStarts.2 ⟨by dsimp only; omega,
        Or.inr ⟨rfl, by dsimp only; omega⟩⟩, rfl⟩
    · rintro ⟨j, ε⟩ hs
      exact Prod.ext (Int.toNat_natCast j) (mem_filter.1 hs).2.symm
    · intro i hi
      have := mem_Icc.1 hi
      dsimp only; omega
    · rintro ⟨j, ε⟩ hs
      obtain ⟨h1, h2⟩ := mem_filter.1 hs
      dsimp only at h2
      subst h2
      have := Double.mem_middleStarts.1 h1
      simp only [Bool.false_eq_true, false_and, true_and, false_or] at this
      exact h j this.2 this.1
  · refine sum_nbij' (fun s => (m : ℤ) - s.1) (fun i => (((m : ℤ) - i).toNat, true)) ?_ ?_ ?_ ?_ ?_
    · intro s hs
      obtain ⟨h1, h2⟩ := mem_filter.1 hs
      have := Double.mem_middleStarts.1 h1
      rw [Bool.not_eq_false] at h2
      rw [h2] at this
      simp only [Bool.true_eq_false, false_and, true_and, or_false] at this
      rw [mem_Icc]; omega
    · intro i hi
      have := mem_Icc.1 hi
      exact mem_filter.2 ⟨Double.mem_middleStarts.2 ⟨by dsimp only; omega,
        Or.inl ⟨rfl, by dsimp only; omega⟩⟩, by simp⟩
    · rintro ⟨j, ε⟩ hs
      obtain ⟨h1, h2⟩ := mem_filter.1 hs
      have := Double.mem_middleStarts.1 h1
      rw [Bool.not_eq_false] at h2
      refine Prod.ext ?_ h2.symm
      dsimp only at this ⊢; omega
    · intro i hi
      have := mem_Icc.1 hi
      dsimp only; omega
    · rintro ⟨j, ε⟩ hs
      obtain ⟨h1, h2⟩ := mem_filter.1 hs
      rw [Bool.not_eq_false] at h2
      dsimp only at h2
      subst h2
      have := Double.mem_middleStarts.1 h1
      simp only [Bool.true_eq_false, false_and, true_and, or_false] at this
      exact h' j this.2

/-! ### The right boundary -/

section Right

variable {β : ℤ → List ℤ}

theorem right_letters (hB : Large.IsWeakBoundary 5 𝓑 I) (hβ : β ∈ 𝓑) {j : ℕ} (hj : j ≤ m)
    (hj' : m < j + 10) : ∀ a ∈ β ((m : ℤ) - j), 0 ≤ a ∧ a ≤ (m : ℤ) - j :=
  letters_of_head (by omega) (hB.head β hβ _ (by omega) (by omega))
    (hB.tail_lt β hβ _ (by omega) (by omega))

theorem right_inv (hm : 10 ≤ m) (hB : Large.IsWeakBoundary 5 𝓑 I) (hβ : β ∈ 𝓑) (u v : ℕ) :
    ∑ s ∈ Double.rightStarts m, Double.ec (refN m (β ((m : ℤ) - s.1))) u v = invF m I u v := by
  have hlet : ∀ s ∈ Double.rightStarts m, ∀ a ∈ β ((m : ℤ) - s.1), 0 ≤ a ∧ a ≤ (m : ℤ) := by
    intro s hs a ha
    have h := Double.mem_rightStarts.1 hs
    have := right_letters hB hβ h.1 h.2.2 a ha
    omega
  -- pairs in increasing order
  have key : ∀ u v : ℕ, u < v → v ≤ m →
      ∑ s ∈ Double.rightStarts m, Double.ec (refN m (β ((m : ℤ) - s.1))) u v = invF m I u v := by
    intro u v huv hv
    have h1 : ((∑ s ∈ Double.rightStarts m, Double.ec (refN m (β ((m : ℤ) - s.1))) u v : ℕ) : ℤ) =
        I ((m : ℤ) - v) ((m : ℤ) - u) := by
      rw [← hB.inv β hβ _ _ (by omega) (by omega)]
      have h2 : ∑ s ∈ Double.rightStarts m, (Double.ec (refN m (β ((m : ℤ) - s.1))) u v : ℤ) =
          ∑ s ∈ Double.rightStarts m,
            (fun j : ℕ => Large.pc (β ((m : ℤ) - j)) ((m : ℤ) - v) ((m : ℤ) - u)) s.1 :=
        sum_congr rfl fun s hs => by
          rw [ec_refN fun a ha => (hlet s hs a ha).2, Large.pc_swap]
      rw [Nat.cast_sum, h2]
      exact sum_rightStarts hm _ (fun i => Large.pc (β i) ((m : ℤ) - v) ((m : ℤ) - u))
        fun _ _ => rfl
    rw [invF, ite_eq_left ⟨by omega, by omega, hv⟩, max_eq_right huv.le, min_eq_left huv.le, ← h1,
      Int.toNat_natCast]
  have hsymm : ∀ u v : ℕ, invF m I u v = invF m I v u := fun u v => by
    unfold invF
    rw [max_comm, min_comm]
    exact if_congr (by omega) rfl rfl
  have hec : ∀ (w : List ℕ) (u v : ℕ), Double.ec w u v = Double.ec w v u := fun w u v => by
    rw [Double.ec_eq_count, Double.ec_eq_count, max_comm, min_comm]
  by_cases h : u ≠ v ∧ u ≤ m ∧ v ≤ m
  · rcases lt_or_gt_of_ne h.1 with h1 | h1
    · exact key u v h1 h.2.2
    · rw [hsymm, ← key v u h1 h.2.1]
      exact sum_congr rfl fun s _ => hec _ _ _
  · rw [invF, ite_eq_right h]
    refine sum_eq_zero fun s hs => ?_
    have hle := fun a ha => (hlet s hs a ha).2
    by_cases huv : u = v
    · subst huv
      have hs' := Double.mem_rightStarts.1 hs
      by_contra h0
      have h1 := Double.ec_pos_iff.1 (Nat.pos_of_ne_zero h0)
      have hn := nodup_refN hle (hB.nodup β hβ _ (by omega) (by omega))
      exact h1.rel (G := ⊤) hn.isChain rfl
    · refine Double.ec_eq_zero_of_not_mem ?_
      rw [mem_refN hle, mem_refN hle]
      by_contra h1
      rw [not_or, not_not, not_not] at h1
      have h2 := (hlet s hs _ h1.1).1
      have h3 := (hlet s hs _ h1.2).1
      omega

theorem right_isBlock (hm : 10 ≤ m) (hB : Large.IsWeakBoundary 5 𝓑 I) :
    Double.IsBlock (Double.mkGraph 0 (m + 1) fun _ _ => true) (Double.rightStarts m) (rightF m 𝓑)
      (invF m I)
      fun v => if v ≤ m ∧ m ≤ v + 3 then 2 else if v + 4 = m ∨ v + 5 = m then 1 else 0 := by
  have hle : ∀ β ∈ 𝓑, ∀ s ∈ Double.rightStarts m, ∀ a ∈ β ((m : ℤ) - s.1), a ≤ (m : ℤ) := by
    intro β hβ s hs a ha
    have h := Double.mem_rightStarts.1 hs
    have := right_letters hB hβ h.1 h.2.2 a ha
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨β, hβ⟩ := hB.nonempty
    exact ⟨_, β, hβ, rfl⟩
  · rintro _ ⟨β, hβ, rfl⟩ s hs
    have h := Double.mem_rightStarts.1 hs
    exact head?_refN (hB.head β hβ _ (by omega) (by omega))
  · rintro _ ⟨β, hβ, rfl⟩ s hs
    have h := Double.mem_rightStarts.1 hs
    exact nodup_refN (hle β hβ s hs) (hB.nodup β hβ _ (by omega) (by omega))
  · rintro _ ⟨β, hβ, rfl⟩ s hs u hu
    have h := Double.mem_rightStarts.1 hs
    obtain ⟨j, ε⟩ := s
    obtain rfl : ε = true := h.2.1
    dsimp only at h
    rw [signOK_true]
    change (j : ℤ) < (u : ℤ)
    dsimp only at hu
    rw [refN, toN, ← List.map_tail, ← List.map_tail] at hu
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hu
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    have := hB.tail_lt β hβ _ (by omega) (by omega) b hb
    omega
  · rintro _ ⟨β, hβ, rfl⟩ u v
    exact right_inv hm hB hβ u v
  · rintro _ ⟨β, hβ, rfl⟩ v
    have h1 : ∀ s ∈ Double.rightStarts m, (Double.lc (refN m (β ((m : ℤ) - s.1))) v : ℤ) =
        (fun j : ℕ => Large.lst (β ((m : ℤ) - j)) ((m : ℤ) - v)) s.1 := by
      intro s hs
      have h := Double.mem_rightStarts.1 hs
      have h2 := hle β hβ s hs
      dsimp only
      cases hl : (β ((m : ℤ) - s.1)).getLast? with
      | none =>
        have := hB.head β hβ ((m : ℤ) - s.1) (by omega) (by omega)
        rw [List.getLast?_eq_none_iff.1 hl] at this
        cases this
      | some a =>
        have := h2 a (List.mem_of_getLast? hl)
        rw [Double.lc_of_last (getLast?_refN hl), Large.lst, hl]
        push_cast
        refine if_congr ?_ rfl rfl
        rw [Option.some.injEq]
        omega
    have h3 := sum_rightStarts hm (fun j : ℕ => Large.lst (β ((m : ℤ) - j)) ((m : ℤ) - v))
      (fun i => Large.lst (β i) ((m : ℤ) - v)) fun _ _ => rfl
    rw [hB.term β hβ, ← sum_congr rfl h1, ← Nat.cast_sum] at h3
    dsimp only
    split_ifs at h3 ⊢ <;> omega

/-- The reflected right boundary connects `m - 5, …, m`. -/
theorem right_connects (hm : 10 ≤ m) (hB : Large.IsBoundary 5 𝓑 I) :
    Double.Connects (Double.rightStarts m) (rightF m 𝓑) {u | m ≤ u + 5 ∧ u ≤ m} := by
  rintro _ ⟨β, hβ, rfl⟩ u hu w hw
  have hu : m ≤ u + 5 ∧ u ≤ m := hu
  have hw : m ≤ w + 5 ∧ w ≤ m := hw
  have h := hB.conn_all β hβ ((m : ℤ) - u) ((m : ℤ) - w) (by omega) (by omega)
  have hlift := Relation.ReflTransGen.lift (r := Large.BExch 5 𝓑 β)
    (p := fun a b => ∃ β' ∈ rightF m 𝓑, Double.ExchOn (Double.rightStarts m)
      (fun s => refN m (β ((m : ℤ) - s.1))) β' a b) (fun a : ℤ => ((m : ℤ) - a).toNat) ?_ _ _ h
  · simpa [Function.onFun] using hlift
  · rintro a b ⟨hab, β', hβ', i, hi, j, hj, h1, h2, h3, h4, h5⟩
    change ∃ β' ∈ rightF m 𝓑, Double.ExchOn (Double.rightStarts m)
      (fun s => refN m (β ((m : ℤ) - s.1))) β' ((m : ℤ) - a).toNat ((m : ℤ) - b).toNat
    have hW := hB.toIsWeakBoundary
    have bound : ∀ γ ∈ 𝓑, ∀ i : ℤ, 0 ≤ i ∧ i < 2 * 5 → ∀ a, (γ i).getLast? = some a →
        0 ≤ a ∧ a ≤ m := by
      intro γ hγ i hi a ha
      have := letters_of_head hi.1 (hW.head γ hγ i hi.1 hi.2) (hW.tail_lt γ hγ i hi.1 hi.2) a
        (List.mem_of_getLast? ha)
      omega
    have ha := bound β hβ i hi a h1
    have hb := bound β hβ j hj b h2
    have hst : ∀ i : ℤ, 0 ≤ i ∧ i < 2 * 5 →
        ((((m : ℤ) - i).toNat, true) : Start ℕ) ∈ Double.rightStarts m ∧
          (m : ℤ) - (((m : ℤ) - i).toNat : ℕ) = i := fun i hi =>
      ⟨Double.mem_rightStarts.2 ⟨by dsimp only; omega, rfl, by dsimp only; omega⟩, by omega⟩
    refine ⟨_, ⟨β', hβ', rfl⟩, by omega, _, (hst i hi).1, _, (hst j hj).1, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only; rw [(hst i hi).2]; exact getLast?_refN h1
    · dsimp only; rw [(hst j hj).2]; exact getLast?_refN h2
    · dsimp only; rw [(hst i hi).2]; exact getLast?_refN h3
    · dsimp only; rw [(hst j hj).2]; exact getLast?_refN h4
    · rintro ⟨c, ε⟩ hc hci hcj
      have hc' := Double.mem_rightStarts.1 hc
      obtain rfl : ε = true := hc'.2.1
      dsimp only at hc' ⊢
      have := h5 ((m : ℤ) - c) (by omega) (by omega)
        (fun e => hci (Prod.ext (by dsimp only; omega) rfl))
        (fun e => hcj (Prod.ext (by dsimp only; omega) rfl))
      simp only [refN, toN, List.getLast?_map, this]

end Right

/-! ### The middle part -/

/-- **The parts of an assembled family of the first appendix** satisfy the requirements of the third
appendix. -/
theorem middlePart (hℓ : 5 ≤ ℓ) (hm : 2 * ℓ ≤ m)
    (hHL : ∀ i : ℤ, 2 * (ℓ : ℤ) ≤ i → i ≤ m → Large.IsHead i (i / 2) (hL i))
    (hHR : ∀ i : ℤ, 10 ≤ i → i ≤ m → Large.IsHead i (i / 2) (hR i))
    (hB : Large.IsBoundary 5 𝓑 I) :
    Double.MiddlePart ℓ m (headF m hL hR) (centreF m) (rightF m 𝓑) (invF m I) := by
  refine ⟨?_, ?_, ?_, right_isBlock (by omega) hB.toIsWeakBoundary, right_connects (by omega) hB⟩
  · rintro ⟨j, ε⟩ hs
    have := Double.mem_middleStarts.1 hs
    cases ε <;> simp at this ⊢ <;> omega
  · intro k hk hk'
    have hmem : ∀ (s s' : Start ℕ), (∀ t : Start ℕ, (t ∈ Double.middleStarts ℓ m ∧
        centreF m t = k) ↔ (t = s ∨ t = s')) →
        (Double.middleStarts ℓ m).filter (fun t => centreF m t = k) = {s, s'} := by
      intro s s' h
      ext t
      rw [mem_filter, h t, mem_insert, mem_singleton]
    rcases lt_trichotomy (2 * k) m with h | h | h
    · refine ⟨(2 * k, false), (2 * k + 1, false), by simp, hmem _ _ ?_⟩
      rintro ⟨j, ε⟩
      rw [Double.mem_middleStarts]
      cases ε <;> simp <;> omega
    · refine ⟨(2 * k, false), (0, true), by simp, hmem _ _ ?_⟩
      rintro ⟨j, ε⟩
      rw [Double.mem_middleStarts]
      cases ε <;> simp <;> omega
    · refine ⟨(2 * k - m, true), (2 * k - m - 1, true), ?_, hmem _ _ ?_⟩
      · intro e
        have := (Prod.mk.inj e).1
        omega
      rintro ⟨j, ε⟩
      rw [Double.mem_middleStarts]
      cases ε <;> simp <;> omega
  · rintro ⟨j, ε⟩ hs
    have := Double.mem_middleStarts.1 hs
    cases ε
    · simp only [Bool.false_eq_true, false_and, true_and, false_or] at this
      have h := hHL j (by omega) (by omega)
      rw [show (j : ℤ) / 2 = ((j / 2 : ℕ) : ℤ) by omega] at h
      exact isHead_toN h
    · simp only [Bool.true_eq_false, false_and, true_and, or_false] at this
      have h := isHead_refN this.1 (hHR ((m : ℤ) - j) (by omega) (by omega))
      rwa [show ((m : ℤ) - ((m : ℤ) - j) / 2).toNat = centreF m (j, true) by
        rw [centreF_true]; omega] at h

/-! ### The inventory -/

theorem tailInv_cast {k : ℕ} (hk : 1 ≤ k) (u v : ℕ) :
    (Double.tailInv k u v : ℤ) = Large.tlInv Large.noQ k u v := by
  rw [Double.tailInv, Nat.cast_add, ← pc_natCast, ← pc_natCast]
  simp only [List.map_cons, List.map_nil, Large.pc_cons_cons, Large.pc_singleton]
  rw [show ((k - 1 : ℕ) : ℤ) = k - 1 by omega, Nat.cast_add, Nat.cast_one, Large.tlInv,
    ite_eq_right (by simp [Large.noQ]), Large.pr_symm (a := (k : ℤ)) (b := k - 1),
    Large.pr_symm (a := (k : ℤ) + 1) (b := k - 1)]
  ring

section Total

variable {bs : List Double.Blk}
  (hHL : ∀ i : ℤ, 2 * (ℓ : ℤ) ≤ i → i ≤ m → Large.IsHead i (i / 2) (hL i))
  (hHR : ∀ i : ℤ, 10 ≤ i → i ≤ m → Large.IsHead i (i / 2) (hR i))

include hHL hHR

/-- The inventory of the third appendix is that of the first appendix. -/
theorem total_eq (hℓ : 5 ≤ ℓ) (hm : 2 * ℓ ≤ m) (hB : Large.IsWeakBoundary 5 𝓑 I') {u v : ℕ}
    (huv : u < v) (hv : v ≤ m) (hI : (Double.blocksInv bs u v : ℤ) = I u v) :
    ((Double.blocksInv bs u v + Double.middleInv ℓ m (headF m hL hR) (invF m I') u v : ℕ) : ℤ) =
      Large.asmInv m ℓ I I' hL hR Large.noQ u v := by
  have h1 := sum_middleStarts (ℓ := ℓ) (m := m)
    (fun s => (Double.ec (headF m hL hR s) u v : ℤ)) (fun i => Large.pc (hL i) u v)
    (fun i => Large.pc (hR i) ((m : ℤ) - v) ((m : ℤ) - u))
    (fun j h1 h2 => by
      have h := hHL j (by omega) (by omega)
      exact ec_toN (fun a ha => (letters_of_head (by omega) h.head h.tail_lt a ha).1) u v)
    (fun j h1 => by
      have h := hHR ((m : ℤ) - j) (by omega) (by omega)
      rw [headF_true, ec_refN (fun a ha => by
        have := letters_of_head (by omega) h.head h.tail_lt a ha; omega), Large.pc_swap])
  have h2 : ∑ k ∈ Icc ℓ (m - 5), (Double.tailInv k u v : ℤ) =
      ∑ k ∈ Icc (ℓ : ℤ) ((m : ℤ) - 5), Large.tlInv Large.noQ k u v := by
    refine sum_nbij' (fun k => (k : ℤ)) (fun k => k.toNat) ?_ ?_ ?_ ?_ ?_
    all_goals simp only [mem_Icc]
    · intro k hk; omega
    · intro k hk; omega
    · intro k hk; omega
    · intro k hk; omega
    · intro k hk; exact tailInv_cast (by omega) u v
  have h3 : (invF m I' u v : ℤ) = I' ((m : ℤ) - v) ((m : ℤ) - u) := by
    rw [invF, ite_eq_left ⟨by omega, by omega, hv⟩, max_eq_right huv.le, min_eq_left huv.le]
    refine Int.toNat_of_nonneg ?_
    obtain ⟨β, hβ⟩ := hB.nonempty
    rw [← hB.inv β hβ _ _ (by omega) (by omega)]
    exact sum_nonneg fun i _ => Large.pc_nonneg _ _ _
  rw [Double.middleInv]
  push_cast
  rw [hI, h1, h2, h3, Large.asmInv]
  ring

/-- **The inventory identities.**  If `Large.asmInv` is twice the indicator of the edges of the graph
`mkGraph 0 (m + 1) a`, then the parts on `ℕ` satisfy the two inventory conditions of the third
appendix. -/
theorem inv_of_asmInv (hℓ : 5 ≤ ℓ) (hm : 2 * ℓ ≤ m) (hB : Large.IsWeakBoundary 5 𝓑 I')
    (hbs : ∀ p ∈ bs.flatMap fun b : Double.Blk => Double.pairsOf b.hd, p.1 < p.2 ∧ p.2 ≤ m)
    (hI : ∀ u v : ℕ, u < v → (Double.blocksInv bs u v : ℤ) = I u v) {a : ℕ → ℕ → Bool}
    (h : ∀ u v : ℕ, u < v → v ≤ m →
      Large.asmInv m ℓ I I' hL hR Large.noQ u v = if a u v = true then 2 else 0) (u v : ℕ) :
    ((Double.mkGraph 0 (m + 1) a).graph.Adj u v →
      Double.blocksInv bs u v + Double.middleInv ℓ m (headF m hL hR) (invF m I') u v = 2) ∧
    (¬ (Double.mkGraph 0 (m + 1) a).graph.Adj u v →
      Double.blocksInv bs u v + Double.middleInv ℓ m (headF m hL hR) (invF m I') u v = 0) := by
  have hadj : (Double.mkGraph 0 (m + 1) a).graph.Adj u v ↔
      u ≠ v ∧ u ≤ m ∧ v ≤ m ∧ a (min u v) (max u v) = true := by
    change (u ≠ v ∧ (0 ≤ u ∧ u < 0 + (m + 1)) ∧ (0 ≤ v ∧ v < 0 + (m + 1)) ∧ _) ↔ _
    constructor
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, by omega, by omega, h4⟩
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, by omega, by omega, h4⟩
  have hec : ∀ w : List ℕ, Double.ec w u v = Double.ec w (min u v) (max u v) := fun w => by
    rw [Double.ec_eq_count, Double.ec_eq_count, min_eq_left (min_le_max), max_eq_right (min_le_max)]
  rw [hadj]
  by_cases hr : u ≠ v ∧ u ≤ m ∧ v ≤ m
  · -- replace the pair by the ordered pair
    have hsym : Double.blocksInv bs u v + Double.middleInv ℓ m (headF m hL hR) (invF m I') u v =
        Double.blocksInv bs (min u v) (max u v) +
          Double.middleInv ℓ m (headF m hL hR) (invF m I') (min u v) (max u v) := by
      have e1 : Double.blocksInv bs u v = Double.blocksInv bs (min u v) (max u v) := by
        rw [Double.blocksInv, Double.blocksInv, min_eq_left (min_le_max), max_eq_right (min_le_max)]
      have e2 : invF m I' u v = invF m I' (min u v) (max u v) := by
        unfold invF
        rw [min_eq_left (min_le_max (a := u) (b := v)), max_eq_right (min_le_max (a := u) (b := v))]
        exact if_congr (by omega) rfl rfl
      rw [e1, Double.middleInv, Double.middleInv, e2]
      congr 2
      congr 1
      · exact sum_congr rfl fun s _ => hec _
      · exact sum_congr rfl fun k _ => by rw [Double.tailInv, Double.tailInv, hec, hec [k, k + 1, k - 1]]
    have h1 := total_eq hHL hHR hℓ hm hB (u := min u v) (v := max u v) (by omega) (by omega)
      (hI _ _ (by omega))
    rw [h _ _ (by omega) (by omega)] at h1
    rw [hsym]
    constructor
    · rintro ⟨-, -, -, h2⟩
      rw [ite_eq_left h2] at h1
      exact_mod_cast h1
    · intro h2
      rw [ite_eq_right fun h3 => h2 ⟨hr.1, hr.2.1, hr.2.2, h3⟩] at h1
      exact_mod_cast h1
  · refine ⟨fun h2 => absurd ⟨h2.1, h2.2.1, h2.2.2.1⟩ hr, fun _ => ?_⟩
    -- every word has distinct letters in `{0, …, m}`
    have hz : ∀ w : List ℕ, w.Nodup → (∀ x ∈ w, x ≤ m) → Double.ec w u v = 0 := by
      intro w hn hw
      by_contra h0
      have h1 := Double.ec_pos_iff.1 (Nat.pos_of_ne_zero h0)
      refine hr ⟨fun e => ?_, hw _ h1.mem.1, hw _ h1.mem.2⟩
      exact h1.rel (G := ⊤) hn.isChain e
    have e1 : Double.blocksInv bs u v = 0 := by
      rw [Double.blocksInv, List.count_eq_zero]
      intro hp
      have := hbs _ hp
      dsimp only at this
      omega
    have e2 : ∀ s ∈ Double.middleStarts ℓ m, Double.ec (headF m hL hR s) u v = 0 := by
      rintro ⟨j, ε⟩ hs
      have hs := Double.mem_middleStarts.1 hs
      cases ε
      · simp only [Bool.false_eq_true, false_and, true_and, false_or] at hs
        have h := hHL j (by omega) (by omega)
        have hl := letters_of_head (by omega) h.head h.tail_lt
        have hn : ∀ a ∈ hL j, 0 ≤ a := fun a ha => (hl a ha).1
        refine hz _ (nodup_toN hn h.nodup) fun x hx => ?_
        have := hl _ ((mem_toN hn).1 hx)
        omega
      · simp only [Bool.true_eq_false, false_and, true_and, or_false] at hs
        have h := hHR ((m : ℤ) - j) (by omega) (by omega)
        have hl := letters_of_head (by omega) h.head h.tail_lt
        have hn : ∀ a ∈ hR ((m : ℤ) - j), a ≤ m := fun a ha => by have := hl a ha; omega
        refine hz _ (nodup_refN hn h.nodup) fun x hx => ?_
        have := hl _ ((mem_refN hn).1 hx)
        omega
    have e3 : ∀ k ∈ Icc ℓ (m - 5), Double.tailInv k u v = 0 := by
      intro k hk
      have hk := mem_Icc.1 hk
      rw [Double.tailInv, hz, hz]
      all_goals simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        List.nodup_nil, not_false_eq_true, and_true]
      all_goals omega
    rw [Double.middleInv, e1, sum_eq_zero e2, sum_eq_zero e3, invF, ite_eq_right hr]
    rfl

end Total

end Eppdc.DenseGlue
