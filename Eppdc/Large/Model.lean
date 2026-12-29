module

public import Eppdc.Large.LeafFlex

/-!
# Isomorphism types of the graphs in Proposition `A1:partial`

The graph in the proposition is determined up to an isomorphism that fixes `u` by the number `m` of the
other vertices, the number `d` of the neighbours of `u` and the number `e` of the deleted edges.

* `Model m d e`: some graph with these numbers on `{0, …, m}` with `u = 0` has a flexible natural order.
* `hasFlexibleOrder_of_model`: this suffices.
-/

@[expose] public section

namespace Eppdc.Large

open Finset

/-- The pairs in `P` have distinct ends in `N`, and different pairs are disjoint. -/
structure PairsIn {α : Type*} (N : Finset α) (P : Finset (α × α)) : Prop where
  ne : ∀ p ∈ P, p.1 ≠ p.2
  left : ∀ p ∈ P, p.1 ∈ N
  right : ∀ p ∈ P, p.2 ∈ N
  disj : ∀ p ∈ P, ∀ q ∈ P, (p.1 = q.1 ∨ p.1 = q.2 ∨ p.2 = q.1 ∨ p.2 = q.2) → p = q

theorem PairsIn.mono {α : Type*} {N : Finset α} {P P' : Finset (α × α)} (h : PairsIn N P)
    (hP : P' ⊆ P) : PairsIn N P' :=
  ⟨fun p hp => h.ne p (hP hp), fun p hp => h.left p (hP hp), fun p hp => h.right p (hP hp),
    fun p hp q hq => h.disj p (hP hp) q (hP hq)⟩

/-- The list of the ends of the pairs. -/
def flat {α : Type*} (P : List (α × α)) : List α := P.flatMap fun p => [p.1, p.2]

section Std

variable {α : Type*}

theorem flat_length (P : List (α × α)) : (flat P).length = 2 * P.length := by
  induction P with
  | nil => rfl
  | cons p P ih =>
    change ([p.1, p.2] ++ flat P).length = _
    rw [List.length_append, ih, List.length_cons]; simp; ring

theorem flat_get (P : List (α × α)) : ∀ (k : ℕ) (hk : k < P.length),
    (flat P)[2 * k]? = some P[k].1 ∧ (flat P)[2 * k + 1]? = some P[k].2 := by
  induction P with
  | nil => intro k hk; simp at hk
  | cons p P ih =>
    intro k hk
    have h : flat (p :: P) = p.1 :: p.2 :: flat P := rfl
    rw [h]
    cases k with
    | zero => exact ⟨rfl, rfl⟩
    | succ k =>
      have := ih k (by simpa using hk)
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring]
      simp only [List.getElem?_cons_succ, List.getElem_cons_succ]
      exact this

variable [DecidableEq α]

omit [DecidableEq α] in
theorem flat_nodup {N : Finset α} {P : Finset (α × α)} (h : PairsIn N P) : (flat P.toList).Nodup := by
  unfold flat
  rw [List.nodup_flatMap]
  refine ⟨fun p hp => ?_, ?_⟩
  · have := h.ne p (Finset.mem_toList.1 hp)
    simp [this]
  · refine (Finset.nodup_toList P).pairwise_of_forall_ne fun p hp q hq hpq => ?_
    intro a ha hb
    apply hpq
    refine h.disj p (Finset.mem_toList.1 hp) q (Finset.mem_toList.1 hq) ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with hb | hb <;> tauto

omit [DecidableEq α] in
theorem mem_flat {N : Finset α} {P : Finset (α × α)} (h : PairsIn N P) {a : α}
    (ha : a ∈ flat P.toList) : a ∈ N := by
  unfold flat at ha
  obtain ⟨p, hp, hap⟩ := List.mem_flatMap.1 ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hap
  rcases hap with rfl | rfl
  · exact h.left p (Finset.mem_toList.1 hp)
  · exact h.right p (Finset.mem_toList.1 hp)

theorem PairsIn.two_mul_card_le {N : Finset α} {P : Finset (α × α)} (h : PairsIn N P) :
    2 * P.card ≤ N.card := by
  rw [← Finset.length_toList, ← flat_length, ← List.toFinset_card_of_nodup (flat_nodup h)]
  exact Finset.card_le_card fun a ha => mem_flat h (List.mem_toFinset.1 ha)

/-- A standard list of a set `K` with a subset `N` and disjoint pairs `P` in `N`: first the pairs, then the
other elements of `N`, then the other elements of `K`. -/
theorem std_list {K N : Finset α} (hN : N ⊆ K) {P : Finset (α × α)} (h : PairsIn N P) :
    ∃ S : List α, S.Nodup ∧ S.toFinset = K ∧ S.length = K.card ∧
      (∀ (i : ℕ) (hi : i < S.length), S[i] ∈ N ↔ i < N.card) ∧
      ∀ (i j : ℕ) (hi : i < S.length) (hj : j < S.length),
        (S[i], S[j]) ∈ P ↔ ∃ k < P.card, i = 2 * k ∧ j = 2 * k + 1 := by
  have hF := flat_nodup h
  let F := flat P.toList
  let R := (N \ F.toFinset).toList
  let T := (K \ N).toList
  have hFN : F.toFinset ⊆ N := fun a ha => mem_flat h (List.mem_toFinset.1 ha)
  have hR : ∀ a, a ∈ R ↔ a ∈ N ∧ a ∉ F := fun a => by
    rw [Finset.mem_toList, mem_sdiff, List.mem_toFinset]
  have hT : ∀ a, a ∈ T ↔ a ∈ K ∧ a ∉ N := fun a => by rw [Finset.mem_toList, mem_sdiff]
  have hFR : (F ++ R).Nodup := List.nodup_append.2 ⟨hF, Finset.nodup_toList _, fun a ha b hb hab =>
    ((hR b).1 hb).2 (hab ▸ ha)⟩
  have hFRm : ∀ a, a ∈ F ++ R ↔ a ∈ N := fun a => by
    rw [List.mem_append, hR]
    constructor
    · rintro (h1 | h1) <;> [exact hFN (List.mem_toFinset.2 h1); exact h1.1]
    · intro h1; by_cases h2 : a ∈ F <;> tauto
  have hFRl : (F ++ R).length = N.card := by
    rw [← List.toFinset_card_of_nodup hFR]
    congr 1; ext a; rw [List.mem_toFinset, hFRm]
  let S := (F ++ R) ++ T
  have hS : S.Nodup := List.nodup_append.2 ⟨hFR, Finset.nodup_toList _, fun a ha b hb hab =>
    ((hT b).1 hb).2 (hab ▸ (hFRm a).1 ha)⟩
  have hSK : S.toFinset = K := by
    ext a
    rw [List.mem_toFinset, List.mem_append, hFRm, hT]
    constructor
    · rintro (h1 | h1) <;> [exact hN h1; exact h1.1]
    · intro h1; by_cases h2 : a ∈ N <;> tauto
  have hSF : ∀ i, i < F.length → S[i]? = F[i]? := fun i hi => by
    rw [List.getElem?_append_left (by rw [List.length_append]; omega), List.getElem?_append_left hi]
  have hFl : F.length = 2 * P.card := by rw [flat_length, Finset.length_toList]
  have hget : ∀ (k : ℕ) (hk : k < P.card), ∃ p ∈ P, S[2 * k]? = some p.1 ∧ S[2 * k + 1]? = some p.2 ∧
      p = P.toList[k]'(by rw [Finset.length_toList]; exact hk) := fun k hk => by
    have h1 := flat_get P.toList k (by rw [Finset.length_toList]; exact hk)
    exact ⟨_, Finset.mem_toList.1 (List.getElem_mem _), by rw [hSF _ (by omega)]; exact h1.1,
      by rw [hSF _ (by omega)]; exact h1.2, rfl⟩
  refine ⟨S, hS, hSK, by rw [← hSK, List.toFinset_card_of_nodup hS], fun i hi => ?_,
    fun i j hi hj => ?_⟩
  · constructor
    · intro h1
      by_contra h2
      have h3 : S[i] ∈ T := by
        rw [List.getElem_append_right (by omega)]; exact List.getElem_mem _
      exact ((hT _).1 h3).2 h1
    · intro h1
      rw [← hFRm, List.getElem_append_left (by omega)]; exact List.getElem_mem _
  · constructor
    · intro h1
      obtain ⟨k, hk, hkp⟩ := List.getElem_of_mem (Finset.mem_toList.2 h1)
      rw [Finset.length_toList] at hk
      obtain ⟨p, hp, h2, h3, h4⟩ := hget k hk
      rw [hkp] at h4
      refine ⟨k, hk, ?_, ?_⟩
      · obtain ⟨h5, h6⟩ := List.getElem?_eq_some_iff.1 h2
        exact (hS.getElem_inj_iff).1 (by rw [h6, h4])
      · obtain ⟨h5, h6⟩ := List.getElem?_eq_some_iff.1 h3
        exact (hS.getElem_inj_iff).1 (by rw [h6, h4])
    · rintro ⟨k, hk, rfl, rfl⟩
      obtain ⟨p, hp, h2, h3, h4⟩ := hget k hk
      rw [List.getElem?_eq_getElem hi, Option.some.injEq] at h2
      rw [List.getElem?_eq_getElem hj, Option.some.injEq] at h3
      rw [h2, h3]; exact hp

end Std

/-- The adjacency relation of the graph on `{0, …, m}` in which `0` has the neighbours `N` and the edges in `P`
are deleted between the other vertices. -/
def Amod (N : Finset ℤ) (P : Finset (ℤ × ℤ)) (x y : ℤ) : Prop := (x = 0 → y ∈ N) ∧ (x ≠ 0 → (x, y) ∉ P)

/-- Some graph on `{0, …, m}` in which `0` has `d` neighbours and in which `e` disjoint edges between
neighbours of `0` are deleted has a flexible natural order. -/
def Model (m : ℤ) (d e : ℕ) : Prop :=
  ∃ (N : Finset ℤ) (P : Finset (ℤ × ℤ)), N ⊆ Icc 1 m ∧ N.card = d ∧ P.card = e ∧ PairsIn N P ∧
    (∀ p ∈ P, p.1 < p.2) ∧ IsFlexible (zG m (Amod N P))

universe u

/-- The first paragraph of the proof of `A1:partial`: it suffices to find, for the given numbers, one graph on
`{0, …, m}` with a flexible natural order. -/
theorem hasFlexibleOrder_of_model {V : Type u} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (K : Finset V) (u : V) (hu : u ∉ K)
    (hmiss : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → ¬ G.Adj a b → G.Adj u a ∧ G.Adj u b)
    (hmatch : ∀ a ∈ K, ∀ b ∈ K, ∀ c ∈ K, a ≠ b → a ≠ c → ¬ G.Adj a b → ¬ G.Adj a c → b = c)
    (hmodel : ∀ e : ℕ, 2 * e ≤ (K.filter fun a => G.Adj u a).card →
      Model K.card (K.filter fun a => G.Adj u a).card e) :
    HasFlexibleOrderFrom G (insert u K) u := by
  let ord : V → ℕ := fun v => K.toList.idxOf v
  have hord : ∀ a ∈ K, ∀ b ∈ K, ord a = ord b → a = b := fun a ha b _ h =>
    (List.idxOf_inj (Finset.mem_toList.2 ha)).1 h
  let N := K.filter fun a => G.Adj u a
  let P := (K ×ˢ K).filter fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ord p.1 < ord p.2
  have hP : ∀ p, p ∈ P ↔ (p.1 ∈ K ∧ p.2 ∈ K) ∧ p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ord p.1 < ord p.2 :=
    fun p => by rw [mem_filter, mem_product]
  have hNK : N ⊆ K := filter_subset _ _
  have hPN : PairsIn N P := by
    refine ⟨fun p hp => ((hP p).1 hp).2.1, fun p hp => ?_, fun p hp => ?_, fun p hp q hq h => ?_⟩
    · obtain ⟨h1, h2, h3, h4⟩ := (hP p).1 hp
      exact mem_filter.2 ⟨h1.1, (hmiss _ h1.1 _ h1.2 h2 h3).1⟩
    · obtain ⟨h1, h2, h3, h4⟩ := (hP p).1 hp
      exact mem_filter.2 ⟨h1.2, (hmiss _ h1.1 _ h1.2 h2 h3).2⟩
    · obtain ⟨⟨p1, p2⟩, p3, p4, p5⟩ := (hP p).1 hp
      obtain ⟨⟨q1, q2⟩, q3, q4, q5⟩ := (hP q).1 hq
      obtain ⟨a, b⟩ := p
      obtain ⟨c, d⟩ := q
      simp only at *
      have p4' : ¬ G.Adj b a := fun h => p4 h.symm
      have q4' : ¬ G.Adj d c := fun h => q4 h.symm
      rcases h with rfl | rfl | rfl | rfl
      · rw [hmatch a p1 b p2 d q2 p3 q3 p4 q4]
      · have := hmatch a p1 b p2 c q1 p3 q3.symm p4 q4'
        subst this; omega
      · have := hmatch b p2 a p1 d q2 p3.symm q3 p4' q4
        subst this; omega
      · rw [hmatch b p2 a p1 c q1 p3.symm q3.symm p4' q4']
  obtain ⟨M, PM, hM, hMc, hPMc, hPM, hlt, hflex⟩ := hmodel P.card hPN.two_mul_card_le
  obtain ⟨S, hS, hSK, hSl, hSN, hSP⟩ := std_list hNK hPN
  obtain ⟨S', hS', hSK', hSl', hSN', hSP'⟩ := std_list hM hPM
  have hcard : S'.length = K.card := by rw [hSl', Int.card_Icc]; omega
  let f : ℕ → V := fun i => S.getD (S'.idxOf ((i : ℤ) + 1)) u
  have hf : ∀ i < K.card, ∃ (k : ℕ) (hk : k < S.length) (hk' : k < S'.length),
      f i = S[k] ∧ S'[k] = (i : ℤ) + 1 := fun i hi => by
    have h1 : (i : ℤ) + 1 ∈ S' := by
      rw [← List.mem_toFinset, hSK', mem_Icc]; omega
    have h2 : S'.idxOf ((i : ℤ) + 1) < S'.length := List.idxOf_lt_length_of_mem h1
    refine ⟨_, by omega, h2, ?_, List.getElem_idxOf h2⟩
    change S.getD _ u = _
    simp [show S'.idxOf ((i : ℤ) + 1) < S.length by omega]
  have hmemK : ∀ (k : ℕ) (hk : k < S.length), S[k] ∈ K := fun k hk => by
    rw [← hSK, List.mem_toFinset]; exact List.getElem_mem hk
  let L := u :: (List.range K.card).map f
  have hLl : L.length = K.card + 1 := by simp [L]
  have hL0 : ∀ h : 0 < L.length, L[0] = u := fun _ => rfl
  have hLs : ∀ i (h : i + 1 < L.length), L[i + 1] = f i := fun i h => by simp [L]
  have hinj : ∀ i < K.card, ∀ j < K.card, f i = f j → i = j := fun i hi j hj hij => by
    obtain ⟨k, hk, hk', h1, h2⟩ := hf i hi
    obtain ⟨l, hl, hl', h3, h4⟩ := hf j hj
    rw [h1, h3] at hij
    obtain rfl := (hS.getElem_inj_iff).1 hij
    omega
  have hnd : L.Nodup := by
    refine List.nodup_cons.2 ⟨fun h => ?_, ?_⟩
    · obtain ⟨i, hi, hiu⟩ := List.mem_map.1 h
      obtain ⟨k, hk, -, h1, -⟩ := hf i (List.mem_range.1 hi)
      exact hu (by rw [← hiu, h1]; exact hmemK k hk)
    · exact List.Nodup.map_on (fun i hi j hj h =>
        hinj i (List.mem_range.1 hi) j (List.mem_range.1 hj) h) List.nodup_range
  have hLW : L.toFinset = insert u K := by
    refine Finset.eq_of_subset_of_card_le (fun v hv => ?_) ?_
    · rcases List.mem_cons.1 (List.mem_toFinset.1 hv) with rfl | hv
      · exact mem_insert_self _ _
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hv
        obtain ⟨k, hk, -, h1, -⟩ := hf i (List.mem_range.1 hi)
        rw [h1]; exact mem_insert_of_mem (hmemK k hk)
    · rw [List.toFinset_card_of_nodup hnd, hLl, card_insert_of_notMem hu]
  obtain ⟨r, hr, hrL, h⟩ := flex_of_list (m := (K.card : ℤ)) G (insert u K) L hnd hLW (by omega)
    (by rw [hLl]; push_cast; ring) (Amod M PM) (by
      intro i j hi hj hij
      obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      rw [hLs j hj]
      obtain ⟨l, hl, hl', h3, h4⟩ := hf j (by omega)
      rw [h3]
      cases i with
      | zero =>
        rw [hL0]
        have h5 : G.Adj u S[l] ↔ S[l] ∈ N :=
          ⟨fun h => mem_filter.2 ⟨hmemK l hl, h⟩, fun h => (mem_filter.1 h).2⟩
        rw [h5, hSN l hl]
        have h6 := hSN' l hl'
        rw [h4, hMc] at h6
        unfold Amod
        rw [Nat.cast_add, Nat.cast_one, h6]
        exact ⟨fun h => ⟨fun _ => h, fun h => absurd rfl h⟩, fun h => h.1 rfl⟩
      | succ i =>
        rw [hLs i (by omega)]
        obtain ⟨k, hk, hk', h1, h2⟩ := hf i (by omega)
        rw [h1]
        have hkl : k ≠ l := by rintro rfl; omega
        have hne : S[k] ≠ S[l] := fun h => hkl ((hS.getElem_inj_iff).1 h)
        have e1 : ¬ G.Adj S[k] S[l] ↔ (S[k], S[l]) ∈ P ∨ (S[l], S[k]) ∈ P := by
          rw [hP, hP]
          constructor
          · intro h
            rcases lt_or_gt_of_ne (fun h' => hne (hord _ (hmemK k hk) _ (hmemK l hl) h')) with h' | h'
            · exact Or.inl ⟨⟨hmemK k hk, hmemK l hl⟩, hne, h, h'⟩
            · exact Or.inr ⟨⟨hmemK l hl, hmemK k hk⟩, hne.symm, fun h2 => h h2.symm, h'⟩
          · rintro (h | h) <;> [exact h.2.2.1; exact fun h2 => h.2.2.1 h2.symm]
        have e2 : ((i : ℤ) + 1, (j : ℤ) + 1) ∈ PM ↔ (S[k], S[l]) ∈ P ∨ (S[l], S[k]) ∈ P := by
          have h7 : ((j : ℤ) + 1, (i : ℤ) + 1) ∉ PM := fun h => by have := hlt _ h; simp only at this; omega
          rw [hSP k l hk hl, hSP l k hl hk, ← hPMc, ← hSP' k l hk' hl', ← hSP' l k hl' hk', h2, h4]
          exact ⟨Or.inl, fun h => h.resolve_right h7⟩
        unfold Amod
        rw [Nat.cast_add, Nat.cast_one, Nat.cast_add, Nat.cast_one]
        have h8 : (i : ℤ) + 1 ≠ 0 := by omega
        rw [e2, ← e1, not_not]
        exact ⟨fun h => ⟨fun h' => absurd h' h8, fun _ => h⟩, fun h => h.2 h8⟩)
    hflex
  refine ⟨r, hr, fun v hv => ?_, h⟩
  rw [← hLW, List.mem_toFinset] at hv
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
  have h0 := hrL 0 (by omega)
  rw [hL0] at h0
  rw [hrL, h0]; omega

end Eppdc.Large
