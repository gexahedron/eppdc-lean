module

public import Eppdc.Large.Avail

/-!
# One deleted edge at two or three neighbours: Lemma `lcl:small`

* `smallOld`: the independent choices for `L₀, …, L₆` in the hypothesis of the lemma.
* `small_flexible_one`, `small_flexible_two`: the two assertions, for all `m ≥ 6`.
-/

@[expose] public section

namespace Eppdc.Large

open Finset

/-- The choices for `L₀, …, L₆` in the hypothesis of Lemma `lcl:small`. -/
def smallOld : Groups :=
  [[[[0]]], [[[1], [2, 1, 0]], [[1, 0], [2, 1]]], [[[3, 1], [4, 1, 2]], [[3, 1, 2], [4, 1]]],
    [[[5, 1, 3, 2], [6, 1, 4, 2, 3]], [[5, 1, 4, 2, 3], [6, 1, 3, 2]]]]

/-- The words at `0⁻, …, 6⁻` are given by a list, all others by `ρ`. -/
def glue (M : List (List ℕ)) (ρ : Start ℤ → List ℤ) (s : Start ℤ) : List ℤ :=
  if s.2 = false ∧ s.1 ≤ 6 then toFam M s.1 else ρ s

/-- An exchange between `u` and `w` that leads from `ρ` to another member of `ℛ`; only the starts `i⁻` with
`7 ≤ i ≤ m` and `i⁺` with `0 ≤ i ≤ m` are considered. -/
def RExch (m : ℤ) (ℛ : Set (Start ℤ → List ℤ)) (ρ : Start ℤ → List ℤ) (u w : ℤ) : Prop :=
  let T := {s : Start ℤ | (0 ≤ s.1 ∧ s.1 ≤ m) ∧ ¬ (s.2 = false ∧ s.1 ≤ 6)}
  u ≠ w ∧ ∃ ρ' ∈ ℛ, ∃ a ∈ T, ∃ b ∈ T, (ρ a).getLast? = some u ∧ (ρ b).getLast? = some w ∧
    (ρ' a).getLast? = some w ∧ (ρ' b).getLast? = some u ∧
    ∀ s ∈ T, s ≠ a → s ≠ b → (ρ' s).getLast? = (ρ s).getLast?

variable {m : ℤ}

theorem glue_small (M : List (List ℕ)) (ρ : Start ℤ → List ℤ) {i : ℤ} (hi : i ≤ 6) :
    glue M ρ (i, false) = toFam M i := ite_eq_left ⟨rfl, hi⟩

theorem glue_large (M : List (List ℕ)) (ρ : Start ℤ → List ℤ) {s : Start ℤ}
    (hs : ¬ (s.2 = false ∧ s.1 ≤ 6)) : glue M ρ s = ρ s := ite_eq_right hs

/-- A sum over the starts after a change of the words at `0⁻, …, 6⁻`. -/
theorem sum_glue {S : Finset (Start ℤ)} (hS : ∀ s, s ∈ S ↔ 0 ≤ s.1 ∧ s.1 ≤ m) (hm : 6 ≤ m)
    {M : List (List ℕ)} (hM : M.length = 7) (ρ : Start ℤ → List ℤ) (f : List ℤ → ℤ) :
    ∑ s ∈ S, f (glue M ρ s) = (M.map fun w => f (castW w)).sum +
      ∑ s ∈ S.filter (fun s => ¬ (s.2 = false ∧ s.1 ≤ 6)), f (ρ s) := by
  rw [← sum_filter_add_sum_filter_not S (fun s => s.2 = false ∧ s.1 ≤ 6)]
  congr 1
  · rw [← sum_toFam, hM]
    refine sum_nbij' (fun s => s.1) (fun i => (i, false)) ?_ ?_ ?_ ?_ ?_
    · intro s hs
      rw [mem_filter, hS] at hs
      exact mem_Ico.2 (by push_cast; omega)
    · intro i hi
      have := mem_Ico.1 hi
      push_cast at this
      rw [mem_filter, hS]; exact ⟨by dsimp only; omega, rfl, by dsimp only; omega⟩
    · rintro ⟨i, b⟩ hs
      rw [mem_filter] at hs
      rw [Prod.mk.injEq]; exact ⟨rfl, hs.2.1.symm⟩
    · intro i _; rfl
    · rintro ⟨i, b⟩ hs
      rw [mem_filter] at hs
      rw [glue, ite_eq_left hs.2]
  · exact sum_congr rfl fun s hs => by rw [glue_large _ _ (mem_filter.1 hs).2]

/-- The tests for the new words: they have the right first letters, are descending from their first
letters, change the inventory by `D`, and have the same last letters as the old ones. -/
def newOk (gs : Groups) (D : FS) : Bool :=
  (prod gs).all fun M => decide (M.length = 7) &&
    decide (M.map (fun w => w.headD 0) = List.range 7) && M.all wordOk &&
    (prod smallOld).all (fun M₀ => vanish none (invs (symW M) ++ smul (-1) (invs (symW M₀)) ++ smul (-1) D)) &&
    (prod smallOld).all (fun M₀ => (M.map fun w => w.getLastD 0).isPerm (M₀.map fun w => w.getLastD 0))

/-- The exchanges between the new choices: the pair `u, w` for every member. -/
def newEx (gs : Groups) (u w : ℕ) : Bool :=
  (prod (lasts gs)).all fun L => (exchs (prod (lasts gs)) L).contains (u, w)

theorem lst_castW {w : List ℕ} (hw : w ≠ []) (v : ℤ) :
    lst (castW w) v = if ((w.getLastD 0 : ℕ) : ℤ) = v then 1 else 0 := by
  unfold lst castW
  rw [List.getLast?_map, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hw]
  simp

theorem wordOk_ne {w : List ℕ} (h : wordOk w = true) : w ≠ [] := by
  rintro rfl; simp [wordOk] at h

/-- The common part of the two assertions of Lemma `lcl:small`. -/
theorem small_flexible {gs : Groups} {D : FS} {N : Finset ℤ} {P : Finset (ℤ × ℤ)}
    (h1 : newOk gs D = true) (h2 : (gs.all fun g => !g.isEmpty) = true)
    (h12 : newEx gs 1 2 = true) (h02 : newEx gs 0 2 = true) (h23 : newEx gs 2 3 = true)
    (hD : ∀ x y : ℤ, 0 ≤ x → x < y → (if x = 0 → y = 1 then 2 else 0) + eval 0 D x y =
      if Amod N P x y then 2 else 0)
    (hm : 6 ≤ m) (ℛ : Set (Start ℤ → List ℤ)) (hne : ℛ.Nonempty)
    (hsys : ∀ ρ ∈ ℛ, ∀ M ∈ prod smallOld, IsSystem (leafG m) (glue M ρ))
    (hconn : ∀ ρ ∈ ℛ, ∀ u w, (3 ≤ u ∧ u ≤ m) → (3 ≤ w ∧ w ≤ m) →
      Relation.ReflTransGen (RExch m ℛ ρ) u w) :
    IsFlexible (zG m (Amod N P)) := by
  have hS : ∀ s, s ∈ (zG m (Amod N P)).starts ↔ 0 ≤ s.1 ∧ s.1 ≤ m := fun s => by
    rw [OGraph.mem_starts]; exact mem_Icc
  have hS' : ∀ s, s ∈ (leafG m).starts ↔ 0 ≤ s.1 ∧ s.1 ≤ m := fun s => by
    rw [OGraph.mem_starts]; exact mem_Icc
  have hSS : (leafG m).starts = (zG m (Amod N P)).starts := rfl
  let M₀ : List (List ℕ) := [[0], [1], [2, 1, 0], [3, 1], [4, 1, 2], [5, 1, 3, 2], [6, 1, 4, 2, 3]]
  have hM₀ : M₀ ∈ prod smallOld := by decide
  have hM₀w : ∀ w ∈ M₀, w ≠ [] := by decide
  have spec : ∀ M ∈ prod gs, M.length = 7 ∧ M.map (fun w => w.headD 0) = List.range 7 ∧
      (∀ w ∈ M, wordOk w = true) ∧
      (∀ x y : ℤ, 0 ≤ x → 0 ≤ y → (M.map fun w => pc (castW w) x y).sum =
        (M₀.map fun w => pc (castW w) x y).sum + eval 0 D x y) ∧
      ∀ v : ℤ, (M.map fun w => lst (castW w) v).sum = (M₀.map fun w => lst (castW w) v).sum := by
    intro M hM
    have h := List.all_eq_true.1 h1 M hM
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩ := h
    refine ⟨a1, a2, a3, fun x y hx hy => ?_, fun v => ?_⟩
    · have := eval_eq_zero (n := 0) (a4 M₀ hM₀) hx hy
      rw [eval_append, eval_append, eval_smul, eval_smul, eval_symW, eval_symW] at this
      linarith
    · have b1 : ∀ L : List (List ℕ), (∀ w ∈ L, w ≠ []) → (L.map fun w => lst (castW w) v).sum =
          ((L.map fun w => w.getLastD 0).map fun k : ℕ => if (k : ℤ) = v then (1 : ℤ) else 0).sum :=
        fun L hL => by
          rw [List.map_map]
          exact congrArg _ (List.map_congr_left fun w hw => lst_castW (hL w hw) v)
      rw [b1 M fun w hw => wordOk_ne (a3 w hw), b1 M₀ hM₀w]
      exact ((List.isPerm_iff.1 (a5 M₀ hM₀)).map _).sum_eq
  have hget : ∀ M ∈ prod gs, ∀ i : ℕ, i < 7 → ∃ w ∈ M, toFam M i = castW w ∧ w.headD 0 = i ∧
      M[i]? = some w := by
    intro M hM i hi
    obtain ⟨a1, a2, -⟩ := spec M hM
    have hi' : i < M.length := by omega
    refine ⟨M[i], List.getElem_mem hi', toFam_natCast M hi', ?_, List.getElem?_eq_getElem hi'⟩
    have h := congrArg (fun L => L[i]?) a2
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi', Option.map_some,
      List.getElem?_range hi, Option.some.injEq] at h
    exact h
  let 𝔖 : Set (Start ℤ → List ℤ) := {σ | ∃ M ∈ prod gs, ∃ ρ ∈ ℛ, σ = glue M ρ}
  suffices FlexibleSet (zG m (Amod N P)) 𝔖 from this.isFlexible
  refine flexibleSet_of_exchange ?_ ?_ ?_
  · obtain ⟨_, M, hM, -⟩ := bset_nonempty h2
    obtain ⟨ρ, hρ⟩ := hne
    exact ⟨_, M, hM, ρ, hρ, rfl⟩
  · rintro _ ⟨M, hM, ρ, hρ, rfl⟩
    obtain ⟨a1, a2, a3, a4, a5⟩ := spec M hM
    have hold := hsys ρ hρ M₀ hM₀
    have hword : ∀ s ∈ (zG m (Amod N P)).starts, (glue M ρ s).head? = some s.1 ∧ (glue M ρ s).Nodup ∧
        ∀ u ∈ (glue M ρ s).tail, SignOK (zG m (Amod N P)) s u := by
      rintro ⟨i, b⟩ hs
      by_cases hsm : b = false ∧ i ≤ 6
      · obtain ⟨rfl, hi⟩ := hsm
        have h0 := (hS _).1 hs
        dsimp only at h0
        obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h0.1
        obtain ⟨w, hw, e1, e2, -⟩ := hget M hM k (by omega)
        have hok := a3 w hw
        rw [glue_small _ _ hi, e1]
        cases w with
        | nil => simp [wordOk] at hok
        | cons a l =>
          obtain rfl : a = k := e2
          unfold wordOk at hok
          rw [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
          have hlt : ∀ b ∈ l, b < a := fun b hb => by simpa using hok.1 b hb
          refine ⟨rfl, ?_, fun u hu => ?_⟩
          · exact List.Nodup.map (fun _ _ h => Int.ofNat_inj.1 h)
              (List.nodup_cons.2 ⟨fun h => lt_irrefl _ (hlt _ h), hok.2⟩)
          · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 (show u ∈ l.map (fun k : ℕ => (k : ℤ)) from hu)
            rw [signOK_false]
            change (b : ℤ) < (a : ℤ)
            exact_mod_cast hlt b hb
      · have := hold.arm (i, b) hs
        rw [glue_large _ _ hsm] at this ⊢
        exact ⟨this.1, this.2.2.1, this.2.2.2⟩
    have hmem : ∀ s ∈ (zG m (Amod N P)).starts, ∀ u ∈ glue M ρ s, 0 ≤ u ∧ u ≤ m := by
      rintro ⟨i, b⟩ hs u hu
      have h0 := (hS _).1 hs
      dsimp only at h0
      by_cases hsm : b = false ∧ i ≤ 6
      · obtain ⟨rfl, hi⟩ := hsm
        obtain ⟨h3, h4, h5⟩ := hword _ hs
        obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h0.1
        obtain ⟨w, hw, e1, e2, -⟩ := hget M hM k (by omega)
        have hu0 : 0 ≤ u := by
          rw [glue_small _ _ hi, e1] at hu
          obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hu; omega
        cases hg : glue M ρ ((k : ℤ), false) with
        | nil => rw [hg] at hu; simp at hu
        | cons a l =>
          rw [hg] at hu h3 h5
          rcases List.mem_cons.1 hu with rfl | hu
          · simp only [List.head?_cons, Option.some.injEq] at h3; omega
          · have := h5 u hu
            rw [signOK_false] at this
            change u < (k : ℤ) at this
            omega
      · have h3 := hold.arm (i, b) hs
        rw [glue_large _ _ hsm] at hu h3
        have h4 := h3.2.1
        cases hg : ρ (i, b) with
        | nil => rw [hg] at hu; simp at hu
        | cons a l =>
          rw [hg] at hu h3
          have h5 : a = i := by have := h3.1; simpa using this
          have h6 : ∀ l : List ℤ, ∀ a, (0 ≤ a ∧ a ≤ m) → (a :: l).IsChain (leafG m).graph.Adj →
              ∀ u ∈ a :: l, 0 ≤ u ∧ u ≤ m := by
            intro l
            induction l with
            | nil => intro a ha _ u hu; rw [List.mem_singleton.1 hu]; exact ha
            | cons c l ih =>
              intro a ha hch u hu
              rw [List.isChain_cons_cons] at hch
              rcases List.mem_cons.1 hu with rfl | hu
              · exact ha
              · exact ih c hch.1.2.2.1 hch.2 u hu
          exact h6 l a (by omega) h3.2.1 u hu
    have hsum : ∀ x y, 0 ≤ x → x < y → y ≤ m → ∑ s ∈ (zG m (Amod N P)).starts, pc (glue M ρ s) x y =
        if Amod N P x y then 2 else 0 := by
      intro x y hx hxy hy
      have b1 := sum_glue hS hm a1 ρ fun w => pc w x y
      have b2 := sum_glue hS hm (M := M₀) rfl ρ fun w => pc w x y
      have b3 : ∑ s ∈ (zG m (Amod N P)).starts, pc (glue M₀ ρ s) x y = if x = 0 → y = 1 then 2 else 0 := by
        have b4 := card_filter_eq (leafG m).starts fun s => UsesEdge (glue M₀ ρ s) x y
        rw [sum_congr rfl fun s hs => (pc_eq_ite (hold.arm s hs).2.2.1 x y).symm] at b4
        rw [← hSS, ← b4]
        have b5 : (leafG m).graph.Adj x y ↔ (x = 0 → y = 1) := zG_adj hx hxy hy
        by_cases h : x = 0 → y = 1
        · rw [ite_eq_left h, hold.edge_twice x y (b5.2 h)]; rfl
        · rw [ite_eq_right h, Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
          intro s hs hu
          apply h; rw [← b5]
          exact hu.rel (hold.arm s hs).2.1
      rw [b1, a4 x y hx (by omega), ← hD x y hx hxy, ← b3, b2]; ring
    have hadj : ∀ s ∈ (zG m (Amod N P)).starts, ∀ x y, x < y → 0 < pc (glue M ρ s) x y →
        (zG m (Amod N P)).graph.Adj x y := by
      intro s hs x y hxy hpos
      have hu := ((pc_pos_iff _ _ _).1 hpos).mem
      have hx := hmem s hs x hu.1
      have hy := hmem s hs y hu.2
      rw [zG_adj hx.1 hxy hy.2]
      by_contra hna
      have h3 := hsum x y hx.1 hxy hy.2
      rw [ite_eq_right hna] at h3
      have := (sum_eq_zero_iff_of_nonneg fun s _ => pc_nonneg _ x y).1 h3 s hs
      omega
    have hedge : ∀ x y, x < y → (zG m (Amod N P)).graph.Adj x y →
        ((zG m (Amod N P)).starts.filter fun s => UsesEdge (glue M ρ s) x y).card = 2 := by
      intro x y hxy hA
      have hv := (zG m (Amod N P)).adj_mem hA
      change x ∈ Icc 0 m ∧ y ∈ Icc 0 m at hv
      rw [mem_Icc, mem_Icc] at hv
      have h3 := hsum x y hv.1.1 hxy hv.2.2
      rw [ite_eq_left ((zG_adj hv.1.1 hxy hv.2.2).1 hA)] at h3
      have h4 := card_filter_eq (zG m (Amod N P)).starts fun s => UsesEdge (glue M ρ s) x y
      rw [sum_congr rfl fun s hs => (pc_eq_ite (hword s hs).2.1 x y).symm, h3] at h4
      exact_mod_cast h4
    refine ⟨fun s hs => ?_, fun u v huv => ?_, fun v hv => ?_⟩
    · obtain ⟨b1, b2, b3⟩ := hword s hs
      refine ⟨b1, isChain_of_pc fun x y hpos => ?_, b2, b3⟩
      rcases lt_trichotomy x y with h | rfl | h
      · exact hadj s hs x y h hpos
      · exfalso
        have := (pc_pos_iff _ _ _).1 hpos
        exact this.rel (G := ⊤) (w := glue M ρ s) b2.isChain rfl
      · rw [pc_swap] at hpos
        exact (hadj s hs y x h hpos).symm
    · rcases lt_trichotomy u v with h | rfl | h
      · exact hedge u v h huv
      · exact absurd huv ((zG m (Amod N P)).graph.irrefl)
      · simp only [usesEdge_comm (u := u)]
        exact hedge v u h huv.symm
    · have b1 := sum_glue hS hm a1 ρ fun w => lst w v
      have b2 := sum_glue hS hm (M := M₀) rfl ρ fun w => lst w v
      rw [a5 v, ← b2] at b1
      have b3 := card_filter_eq (zG m (Amod N P)).starts fun s => (glue M ρ s).getLast? = some v
      have b4 := card_filter_eq (leafG m).starts fun s => (glue M₀ ρ s).getLast? = some v
      rw [hold.term_twice v hv] at b4
      unfold lst at b1
      rw [b1, ← hSS, ← b4] at b3
      exact_mod_cast b3
  · rintro _ ⟨M, hM, ρ, hρ, rfl⟩ u hu w hw
    have a1 := (spec M hM).1
    have a3 := (spec M hM).2.2.1
    have hs : ∀ u w, Relation.ReflTransGen (SysExch (zG m (Amod N P)) 𝔖 (glue M ρ)) u w →
        Relation.ReflTransGen (SysExch (zG m (Amod N P)) 𝔖 (glue M ρ)) w u :=
      fun u w h => rtg_symm (fun _ _ h => h.symm) h
    -- exchanges at the first arms
    have hex : ∀ u w : ℕ, u ≠ w → newEx gs u w = true →
        SysExch (zG m (Amod N P)) 𝔖 (glue M ρ) u w := by
      intro u w huw h
      have hL : M.map (fun w => w.getLastD 0) ∈ prod (lasts gs) :=
        (mem_prod_map (fun w : List ℕ => w.getLastD 0) gs _).2 ⟨M, hM, rfl⟩
      have h3 := List.contains_iff_mem.1 (List.all_eq_true.1 h _ hL)
      unfold exchs at h3
      obtain ⟨L', hL', h4⟩ := List.mem_flatMap.1 h3
      obtain ⟨M', hM', rfl⟩ := (mem_prod_map (fun w : List ℕ => w.getLastD 0) gs _).1 hL'
      have hl : (M.map fun w => w.getLastD 0).length = (M'.map fun w => w.getLastD 0).length := by
        rw [List.length_map, List.length_map, a1, (spec M' hM').1]
      have hfam : ∀ M ∈ prod gs, ∀ (a : ℕ) (u : ℕ), (M.map fun w => w.getLastD 0)[a]? = some u →
          a < 7 ∧ (glue M ρ ((a : ℤ), false)).getLast? = some (u : ℤ) := by
        intro M hM a u h
        have ha : a < 7 := by
          have := (List.getElem?_eq_some_iff.1 h).1
          rwa [List.length_map, (spec M hM).1] at this
        obtain ⟨w, hw, e1, -, e3⟩ := hget M hM a ha
        rw [List.getElem?_map, e3] at h
        have hne := wordOk_ne ((spec M hM).2.2.1 w hw)
        refine ⟨ha, ?_⟩
        rw [glue_small _ _ (by omega), e1, castW, List.getLast?_map, List.getLast?_eq_some_getLast hne]
        simp only [Option.map_some, Option.some.injEq] at h ⊢
        rw [← h, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne]; rfl
      have hglue : ∀ s : Start ℤ, ¬ (s.2 = false ∧ s.1 ≤ 6) → glue M' ρ s = glue M ρ s := fun s h => by
        rw [glue_large _ _ h, glue_large _ _ h]
      have main : ∀ a b : ℕ, ∀ u w : ℕ, u ≠ w → (M.map fun w => w.getLastD 0)[a]? = some u →
          (M'.map fun w => w.getLastD 0)[a]? = some w → (M.map fun w => w.getLastD 0)[b]? = some w →
          (M'.map fun w => w.getLastD 0)[b]? = some u →
          (∀ i, i ≠ a → i ≠ b → (M'.map fun w => w.getLastD 0)[i]? = (M.map fun w => w.getLastD 0)[i]?) →
          SysExch (zG m (Amod N P)) 𝔖 (glue M ρ) u w := by
        intro a b u w huw c1 c2 c3 c4 c5
        obtain ⟨ha, d1⟩ := hfam M hM a u c1
        obtain ⟨-, d2⟩ := hfam M' hM' a w c2
        obtain ⟨hb, d3⟩ := hfam M hM b w c3
        obtain ⟨-, d4⟩ := hfam M' hM' b u c4
        refine ⟨by exact_mod_cast huw, _, ⟨M', hM', ρ, hρ, rfl⟩, (a, false), (hS _).2 (by dsimp only; omega),
          (b, false), (hS _).2 (by dsimp only; omega), d1, d3, d2, d4, ?_⟩
        rintro ⟨i, β⟩ hs hsa hsb
        by_cases hsm : β = false ∧ i ≤ 6
        · obtain ⟨rfl, hi⟩ := hsm
          have h0 := (hS _).1 hs
          dsimp only at h0
          obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h0.1
          have hk : k < 7 := by omega
          have c6 := c5 k (fun h => hsa (by rw [h])) (fun h => hsb (by rw [h]))
          have hkl : k < (M.map fun w => w.getLastD 0).length := by rw [List.length_map, a1]; exact hk
          rw [List.getElem?_eq_getElem hkl] at c6
          rw [(hfam M' hM' k _ c6).2, (hfam M hM k _ (List.getElem?_eq_getElem hkl)).2]
        · rw [hglue _ hsm]
      generalize hd : diffs (M.map fun w => w.getLastD 0) (M'.map fun w => w.getLastD 0) = d at h4
      match d, hd with
      | [], _ => simp at h4
      | [_], _ => simp at h4
      | _ :: _ :: _ :: _, _ => simp at h4
      | [(p, q), (q', p')], hd =>
        simp only at h4
        split_ifs at h4 with h5
        swap
        · simp at h4
        rw [Bool.and_eq_true] at h5
        obtain rfl := Nat.eq_of_beq_eq_true h5.1
        obtain rfl := Nat.eq_of_beq_eq_true h5.2
        obtain ⟨a, b, -, c1, c2, c3, c4, c5⟩ := diffs_two hl hd
        simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h4
        rcases h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact main a b _ _ huw c1 c2 c3 c4 c5
        · exact main b a _ _ huw c3 c4 c1 c2 fun i h h' => c5 i h' h
    have r12 := Relation.ReflTransGen.single (hex 1 2 (by norm_num) h12)
    have r02 := Relation.ReflTransGen.single (hex 0 2 (by norm_num) h02)
    have r23 := Relation.ReflTransGen.single (hex 2 3 (by norm_num) h23)
    -- exchanges at the other arms
    have hρ3 : ∀ u, 3 ≤ u → u ≤ m →
        Relation.ReflTransGen (SysExch (zG m (Amod N P)) 𝔖 (glue M ρ)) u 3 := by
      intro u h3 h4
      refine (hconn ρ hρ u 3 ⟨h3, h4⟩ (by omega)).lift id fun p q h => ?_
      obtain ⟨hne, ρ', hρ', a, ha, b, hb, c1, c2, c3, c4, c5⟩ := h
      refine ⟨hne, _, ⟨M, hM, ρ', hρ', rfl⟩, a, (hS _).2 ha.1, b, (hS _).2 hb.1, ?_, ?_, ?_, ?_,
        fun s hs h6 h7 => ?_⟩
      · rw [glue_large _ _ ha.2]; exact c1
      · rw [glue_large _ _ hb.2]; exact c2
      · rw [glue_large _ _ ha.2]; exact c3
      · rw [glue_large _ _ hb.2]; exact c4
      · by_cases hsm : s.2 = false ∧ s.1 ≤ 6
        · rw [glue, glue, ite_eq_left hsm, ite_eq_left hsm]
        · rw [glue_large _ _ hsm, glue_large _ _ hsm]
          exact c5 s ⟨(hS _).1 hs, hsm⟩ h6 h7
    have all3 : ∀ u, 0 ≤ u → u ≤ m →
        Relation.ReflTransGen (SysExch (zG m (Amod N P)) 𝔖 (glue M ρ)) u 3 := by
      intro u h3 h4
      rcases (by omega : u = 0 ∨ u = 1 ∨ u = 2 ∨ 3 ≤ u) with rfl | rfl | rfl | h5
      · exact r02.trans r23
      · exact r12.trans r23
      · exact r23
      · exact hρ3 u h5 h4
    have hu := mem_Icc.1 (show u ∈ Icc 0 m from hu)
    have hw := mem_Icc.1 (show w ∈ Icc 0 m from hw)
    exact (all3 u hu.1 hu.2).trans (hs _ _ (all3 w hw.1 hw.2))

set_option maxRecDepth 100000 in
/-- **Lemma `lcl:small` (i):** the graph obtained from `Λ_m` by adding `03` and deleting `13`; here `m ≥ 6`, and
`ℛ` is as in the lemma. -/
theorem small_flexible_one (hm : 6 ≤ m) (ℛ : Set (Start ℤ → List ℤ)) (hne : ℛ.Nonempty)
    (hsys : ∀ ρ ∈ ℛ, ∀ M ∈ prod smallOld, IsSystem (leafG m) (glue M ρ))
    (hconn : ∀ ρ ∈ ℛ, ∀ u w, (3 ≤ u ∧ u ≤ m) → (3 ≤ w ∧ w ≤ m) →
      Relation.ReflTransGen (RExch m ℛ ρ) u w) :
    IsFlexible (zG m (Amod {1, 3} {(1, 3)})) := by
  refine small_flexible (gs := smallRow1.2.2.take 3) (D := [(2, co 0, co 3), (-2, co 1, co 3)]) (by decide)
    (by decide) (by decide) (by decide) (by decide) (fun x y hx hxy => ?_) hm ℛ hne hsys hconn
  simp only [Amod, eval_cons, eval_nil, val_co, pr, mem_insert, mem_singleton, Prod.mk.injEq]
  split_ifs <;> omega

set_option maxRecDepth 100000 in
/-- **Lemma `lcl:small` (ii):** the graph obtained from `Λ_m` by adding `02` and `03` and deleting `13`; here
`m ≥ 6`, and `ℛ` is as in the lemma. -/
theorem small_flexible_two (hm : 6 ≤ m) (ℛ : Set (Start ℤ → List ℤ)) (hne : ℛ.Nonempty)
    (hsys : ∀ ρ ∈ ℛ, ∀ M ∈ prod smallOld, IsSystem (leafG m) (glue M ρ))
    (hconn : ∀ ρ ∈ ℛ, ∀ u w, (3 ≤ u ∧ u ≤ m) → (3 ≤ w ∧ w ≤ m) →
      Relation.ReflTransGen (RExch m ℛ ρ) u w) :
    IsFlexible (zG m (Amod {1, 2, 3} {(1, 3)})) := by
  refine small_flexible (gs := smallRow2.2.2.take 3)
    (D := [(2, co 0, co 2), (2, co 0, co 3), (-2, co 1, co 3)]) (by decide)
    (by decide) (by decide) (by decide) (by decide) (fun x y hx hxy => ?_) hm ℛ hne hsys hconn
  simp only [Amod, eval_cons, eval_nil, val_co, pr, mem_insert, mem_singleton, Prod.mk.injEq]
  split_ifs <;> omega

end Eppdc.Large
