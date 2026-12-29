module

public import Eppdc.Short.Code

/-!
# Families of words that are systems (Lemma `A2:blocks`, first assertion)

* `IsFam.isSystem`: a family of words that satisfies the sign conditions and has the code of a
  system is a system on `natOrder m adj`.
* `IsFam.paired`: exactly two words end at every vertex.
-/

@[expose] public section

namespace Eppdc.Short

open SimpleGraph

variable {m : ℕ} {adj : ℕ → ℕ → Bool} {L : List Entry}

namespace IsFam

variable (H : IsFam m adj L)
include H

theorem fst_le {x : Entry} (hx : x ∈ L) : x.1.1 ≤ m := by
  obtain ⟨h1, -, -, h4, -⟩ := okEntry_spec (H.ok x hx)
  exact h4 _ (List.mem_of_mem_head? h1)

theorem last_le {x : Entry} (hx : x ∈ L) : last x.2 ≤ m :=
  (okEntry_spec (H.ok x hx)).2.2.2.1 _ (last_mem (ne_nil_of_ok (H.ok x hx)))

theorem pairs_lt {x : Entry} (hx : x ∈ L) {k : ℕ} (hk : k ∈ pairs x.2) : k < 144 := by
  have h4 := (okEntry_spec (H.ok x hx)).2.2.2.1
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_pairs hk
  exact pairCode_lt (Nat.lt_succ_of_le ((h4 a ha).trans H.le))
    (Nat.lt_succ_of_le ((h4 b hb).trans H.le))

omit H in
/-- The digits count the entries with a property. -/
theorem count_eq_countP (k : ℕ) (p : Entry → Prop) [DecidablePred p]
    (h : ∀ x ∈ L, (exps x).count k = if p x then 1 else 0) :
    (L.flatMap exps).count k = L.countP p := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    rw [List.flatMap_cons, List.count_append, h x List.mem_cons_self,
      ih fun y hy => h y (List.mem_cons_of_mem _ hy), List.countP_cons, add_comm]
    simp

theorem count_start {s : ℕ × Bool} (hs : s.1 ≤ m) : L.countP (fun x => x.1 = s) = 1 := by
  have hm := H.le
  have hb : s.2.toNat ≤ 1 := Bool.toNat_le _
  rw [← count_eq_countP (156 + (2 * s.1 + s.2.toNat)) (fun x => x.1 = s), H.count_exps (by omega)]
  · unfold digit
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  · intro x hx
    have h1 := H.last_le hx
    have h2 : 156 + (2 * s.1 + s.2.toNat) ∉ pairs x.2 := fun h => by
      have := H.pairs_lt hx h; omega
    have h3 : (144 + last x.2 == 156 + (2 * s.1 + s.2.toNat)) = false := by
      rw [beq_eq_false_iff_ne]; omega
    rw [exps, List.count_cons, List.count_cons, List.count_eq_zero_of_not_mem h2, h3]
    obtain ⟨⟨i, ε⟩, w⟩ := x
    obtain ⟨j, δ⟩ := s
    by_cases h : i = j ∧ ε = δ
    · obtain ⟨rfl, rfl⟩ := h; simp
    · have h' : ¬ (156 + (2 * i + ε.toNat) = 156 + (2 * j + δ.toNat)) := by
        intro e
        apply h
        cases ε <;> cases δ <;> simp at e ⊢ <;> omega
      have h'' : ¬ ((i, ε) = (j, δ)) := fun e => h (Prod.mk.inj e)
      simp only [h'', ite_false]
      simpa using h'

theorem count_last {v : ℕ} (hv : v ≤ m) : L.countP (fun x => last x.2 = v) = 2 := by
  have hm := H.le
  rw [← count_eq_countP (144 + v) (fun x => last x.2 = v), H.count_exps (by omega)]
  · unfold digit
    rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
  · intro x hx
    have h2 : 144 + v ∉ pairs x.2 := fun h => by
      have := H.pairs_lt hx h; omega
    have h3 : (156 + (2 * x.1.1 + x.1.2.toNat) == 144 + v) = false := by
      rw [beq_eq_false_iff_ne]; omega
    rw [exps, List.count_cons, List.count_cons, List.count_eq_zero_of_not_mem h2, h3]
    simp

theorem count_pair {i j : ℕ} (hij : i < j) (hj : j ≤ m) :
    L.countP (fun x => pairCode i j ∈ pairs x.2) = if adj i j = true then 2 else 0 := by
  have hm := H.le
  have hk : pairCode i j = 12 * i + j := ite_eq_left hij
  rw [← count_eq_countP (pairCode i j) (fun x => pairCode i j ∈ pairs x.2),
    H.count_exps (by rw [hk]; omega)]
  · unfold digit
    rw [hk, ite_eq_left (by omega)]
    have h1 : (12 * i + j) / 12 = i := by omega
    have h2 : (12 * i + j) % 12 = j := by omega
    rw [h1, h2]
    simp [hij, hj]
  · intro x hx
    obtain ⟨-, h2, -, h4, -⟩ := okEntry_spec (H.ok x hx)
    have h3 : (156 + (2 * x.1.1 + x.1.2.toNat) == pairCode i j) = false := by
      rw [beq_eq_false_iff_ne, hk]; omega
    have h5 : (144 + last x.2 == pairCode i j) = false := by
      rw [beq_eq_false_iff_ne, hk]; omega
    rw [exps, List.count_cons, List.count_cons, h3, h5]
    have hn := nodup_pairs (fun a ha => Nat.lt_succ_of_le ((h4 a ha).trans H.le)) h2
    simp [hn.count]

theorem keys_nodup : (L.map Prod.fst).Nodup := by
  rw [List.nodup_iff_count_le_one]
  intro s
  by_cases hs : s ∈ L.map Prod.fst
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hs
    have := H.count_start (s := x.1) (H.fst_le hx)
    rw [List.count, List.countP_map]
    refine le_of_eq (Eq.trans (List.countP_congr fun y _ => ?_) this)
    simp
  · rw [List.count_eq_zero_of_not_mem hs]; omega

theorem look_eq {x : Entry} (hx : x ∈ L) : look L x.1 = x.2 := by
  unfold look
  have hn := H.keys_nodup
  have : L.find? (fun y => decide (y.1 = x.1)) = some x := by
    clear H
    induction L with
    | nil => simp at hx
    | cons y L ih =>
      rw [List.map_cons, List.nodup_cons] at hn
      rcases List.mem_cons.1 hx with rfl | hx
      · simp
      · have : y.1 ≠ x.1 := fun e => hn.1 (e ▸ List.mem_map_of_mem hx)
        rw [List.find?_cons_of_neg (by simpa using this)]
        exact ih hx hn.2
  rw [this]; rfl

theorem exists_entry {s : ℕ × Bool} (hs : s.1 ≤ m) : ∃ x ∈ L, x.1 = s := by
  have h := H.count_start hs
  have : 0 < L.countP (fun x => x.1 = s) := by omega
  obtain ⟨x, hx, h⟩ := List.countP_pos_iff.1 this
  exact ⟨x, hx, by simpa using h⟩

theorem mem_look {s : ℕ × Bool} (hs : s.1 ≤ m) : (s, look L s) ∈ L := by
  obtain ⟨x, hx, rfl⟩ := H.exists_entry hs
  rw [H.look_eq hx]; exact hx

theorem mem_look' (s : Start (Fin (m + 1))) : (((s.1 : ℕ), s.2), look L (s.1, s.2)) ∈ L :=
  H.mem_look (Nat.le_of_lt_succ s.1.2)

/-- The number of starts whose word has a property. -/
theorem card_starts (p : List ℕ → Prop) [DecidablePred p] :
    ((Finset.univ : Finset (Start (Fin (m + 1)))).filter fun s => p (look L (s.1, s.2))).card =
      L.countP fun x => p x.2 := by
  classical
  have hL : L.Nodup := List.Nodup.of_map _ H.keys_nodup
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hL.filter _)]
  refine Finset.card_bij (fun s _ => (((s.1 : ℕ), s.2), look L (s.1, s.2))) ?_ ?_ ?_
  · intro s hs
    simpa using ⟨H.mem_look' s, (Finset.mem_filter.1 hs).2⟩
  · intro s _ t _ h
    have := (Prod.mk.inj (Prod.mk.inj h).1)
    exact Prod.ext (Fin.ext this.1) this.2
  · intro x hx
    obtain ⟨hx, hp⟩ : x ∈ L ∧ p x.2 := by simpa using hx
    refine ⟨(⟨x.1.1, Nat.lt_succ_of_le (H.fst_le hx)⟩, x.1.2), ?_, ?_⟩
    · simpa [H.look_eq hx] using hp
    · simp [H.look_eq hx]

theorem fam_getLast? (s : Start (Fin (m + 1))) :
    (fam m L s).getLast? = some (Fin.ofNat (m + 1) (tlab m L s)) := by
  have hne := ne_nil_of_ok (H.ok _ (H.mem_look' s))
  unfold fam toFin tlab last
  rw [List.getLast?_map, List.getLastD_eq_getLast?, List.getLast?_eq_getLast_of_ne_nil hne]
  rfl

theorem tlab_le (s : Start (Fin (m + 1))) : tlab m L s ≤ m := H.last_le (H.mem_look' s)

theorem fam_last_iff (s : Start (Fin (m + 1))) (v : Fin (m + 1)) :
    (fam m L s).getLast? = some v ↔ tlab m L s = v := by
  rw [H.fam_getLast?, Option.some_inj, Fin.ext_iff, val_ofNat (H.tlab_le s)]

/-- **Lemma `A2:blocks`, first assertion**: a family of words that satisfies the sign conditions,
whose inventory is twice the sum of the edges and in which two words end at every vertex is a
system. -/
theorem isSystem : IsSystem (natOrder m adj) (fam m L) := by
  have hst : (natOrder m adj).starts = Finset.univ := by
    ext s; simp [OGraph.starts, natOrder, OGraph.ofGraph]
  have huse : ∀ {u v : Fin (m + 1)}, u < v →
      ((natOrder m adj).starts.filter fun s => UsesEdge (fam m L s) u v).card =
        if adj u v = true then 2 else 0 := by
    intro u v huv
    rw [← H.count_pair (show (u : ℕ) < v from huv) (Nat.le_of_lt_succ v.2),
      ← H.card_starts (fun w => pairCode u v ∈ pairs w), hst]
    congr 1
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact usesEdge_toFin H.le (okEntry_spec (H.ok _ (H.mem_look' s))).2.2.2.1
  have hsymm : ∀ (w : List (Fin (m + 1))) u v, UsesEdge w u v ↔ UsesEdge w v u :=
    fun w u v => or_comm
  have hadj : ∀ s u v, UsesEdge (fam m L s) u v → u ≠ v → (natGraph m adj).Adj u v := by
    have key : ∀ s (u v : Fin (m + 1)), u < v → UsesEdge (fam m L s) u v → adj u v = true := by
      intro s u v huv h
      by_contra hn
      have h0 := huse huv
      rw [ite_eq_right hn, Finset.card_eq_zero] at h0
      have : s ∈ (natOrder m adj).starts.filter fun s => UsesEdge (fam m L s) u v := by
        rw [hst]; simpa using h
      rw [h0] at this
      simp at this
    intro s u v h hne
    rcases lt_or_gt_of_ne hne with huv | huv
    · exact Or.inl ⟨huv, key s u v huv h⟩
    · exact Or.inr ⟨huv, key s v u huv ((hsymm _ _ _).1 h)⟩
  refine ⟨fun s _ => ?_, fun u v huv => ?_, fun v _ => ?_⟩
  · obtain ⟨h1, h2, -, h4, h5⟩ := okEntry_spec (H.ok _ (H.mem_look' s))
    have hn : (fam m L s).Nodup := by
      refine h2.map_on fun a ha b hb e => ?_
      have := congrArg Fin.val e
      rwa [val_ofNat (h4 a ha), val_ofNat (h4 b hb)] at this
    refine ⟨?_, ?_, hn, ?_⟩
    · unfold fam toFin
      rw [List.head?_map, h1]
      simp only [Option.map_some, Option.some_inj]
      exact Fin.ext (val_ofNat (Nat.le_of_lt_succ s.1.2))
    · have key : ∀ w : List (Fin (m + 1)), w.Nodup →
          (∀ u v, UsesEdge w u v → u ≠ v → (natGraph m adj).Adj u v) →
          w.IsChain (natGraph m adj).Adj := by
        intro w
        induction w with
        | nil => intro _ _; exact List.IsChain.nil
        | cons a l ih =>
          intro hn h
          cases l with
          | nil => exact List.IsChain.singleton _
          | cons b l =>
            refine List.IsChain.cons_cons (h a b (usesEdge_cons_cons.2 (Or.inl (Or.inl ⟨rfl, rfl⟩)))
              ?_) (ih (List.nodup_cons.1 hn).2 fun u v huv => h u v huv.cons)
            rintro rfl
            simp at hn
      exact key _ hn fun u v => hadj s u v
    · intro u hu
      unfold fam toFin at hu
      rw [← List.map_tail] at hu
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hu
      have h6 := h5 a ha
      have h7 := val_ofNat (h4 a (List.mem_of_mem_tail ha))
      unfold SignOK
      change if s.2 = true then ((s.1 : ℕ) : ℤ) < ((Fin.ofNat (m + 1) a : Fin (m + 1)) : ℕ)
        else (((Fin.ofNat (m + 1) a : Fin (m + 1)) : ℕ) : ℤ) < ((s.1 : ℕ) : ℤ)
      rw [h7]
      split_ifs with hs
      · rw [ite_eq_left hs] at h6; exact_mod_cast h6
      · rw [ite_eq_right hs] at h6; exact_mod_cast h6
  · rcases huv with ⟨huv, h⟩ | ⟨huv, h⟩
    · rw [huse huv, ite_eq_left h]
    · refine Eq.trans ?_ ((huse huv).trans (ite_eq_left h))
      congr 1
      ext s
      simp only [Finset.mem_filter, hsymm _ u v]
  · rw [← H.count_last (Nat.le_of_lt_succ v.2), ← H.card_starts (fun w => last w = v), hst]
    congr 1
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact H.fam_last_iff s v

/-- Exactly two words end at every vertex. -/
theorem paired : Paired (tlab m L) := by
  rw [paired_iff_card]
  intro v
  by_cases hv : v ≤ m
  · right
    exact (H.card_starts (fun w => last w = v)).trans (H.count_last hv)
  · left
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro s _ h
    exact hv (h ▸ H.tlab_le s)

theorem exists_tlab {v : ℕ} (hv : v ≤ m) : ∃ s, tlab m L s = v := by
  have := (H.card_starts (fun w => last w = v)).trans (H.count_last hv)
  have h : 0 < ((Finset.univ : Finset (Start (Fin (m + 1)))).filter
    fun s => last (look L (s.1, s.2)) = v).card := by omega
  obtain ⟨s, hs⟩ := Finset.card_pos.1 h
  exact ⟨s, (Finset.mem_filter.1 hs).2⟩

end IsFam

end Eppdc.Short
