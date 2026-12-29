module

public import Eppdc.Large.Heads
public import Eppdc.Large.Tables

/-!
# The sum of the inventories of the heads

* `sum_lam`: the inventory of `𝓑₁₀` and of the heads `λ₁₀, …, λ_{4g+11}` compared with the rays and the
  tails with small centres; this contains Lemma `A1:lowcentres` and the induction in Lemma `A1:gamma`.
* `asmInv_eq`: the comparison of an assembled family with the reference system.
* `repl`: the replacement of a prefix of `λ_i`, with Lemma `A1:prefix` in the form that is used here.
-/

@[expose] public section

namespace Eppdc.Large

open Finset Sy

/-- No short tails. -/
abbrev noQ : ℤ → Bool := fun _ => false

/-- The inventory of the two tails with a fixed centre, as a formal sum. -/
def tlFS (k : ℤ) : FS := [(1, co (k - 1), co k), (1, co k, co (k + 1)), (2, co (k - 1), co (k + 1))]

variable {x y m ℓ : ℤ}

theorem eval_tlFS (n k : ℤ) : eval n (tlFS k) x y = tlInv noQ k x y := by
  simp [tlFS, tlInv]; ring

theorem eval_coW (n : ℤ) (w : List ℤ) : eval n (inv (coW w)) x y = pc w x y := by
  rw [eval_inv, map_val_coW]

theorem Icc_eq_cons (a b : ℤ) (h : a ≤ b) (f : ℤ → ℤ) :
    ∑ i ∈ Icc a b, f i = f a + ∑ i ∈ Icc (a + 1) b, f i := by
  rw [sum_Icc_split f (b := a) (by omega) h, Icc_self, sum_singleton]

theorem Icc_eq_snoc (a b : ℤ) (h : a ≤ b + 1) (f : ℤ → ℤ) :
    ∑ i ∈ Icc a (b + 1), f i = ∑ i ∈ Icc a b, f i + f (b + 1) := by
  rw [sum_Icc_split f (b := b) h (by omega), Icc_self, sum_singleton]

theorem Icc_eq_zero (a b : ℤ) (h : b < a) (f : ℤ → ℤ) : ∑ i ∈ Icc a b, f i = 0 := by
  rw [Icc_eq_empty (by omega), sum_empty]

/-- A sum up to the end of a group. -/
theorem sum_group (a : ℤ) (g : ℕ) (ha : a ≤ 4 * g + 12) (f : ℤ → ℤ) :
    ∑ i ∈ Icc a (4 * ((g + 1 : ℕ) : ℤ) + 11), f i = ∑ i ∈ Icc a (4 * (g : ℤ) + 11), f i +
      (f (4 * g + 12) + f (4 * g + 13) + f (4 * g + 14) + f (4 * g + 15)) := by
  rw [show 4 * ((g + 1 : ℕ) : ℤ) + 11 = 4 * g + 11 + 1 + 1 + 1 + 1 by push_cast; ring,
    Icc_eq_snoc _ _ (by omega), Icc_eq_snoc _ _ (by omega), Icc_eq_snoc _ _ (by omega),
    Icc_eq_snoc _ _ (by omega)]
  rw [show 4 * (g : ℤ) + 11 + 1 = 4 * g + 12 by ring, show 4 * (g : ℤ) + 12 + 1 = 4 * g + 13 by ring,
    show 4 * (g : ℤ) + 13 + 1 = 4 * g + 14 by ring, show 4 * (g : ℤ) + 14 + 1 = 4 * g + 15 by ring]
  ring

theorem rayI_T (n : ℤ) : rayI (4 * n + 12) x y = RA (2 * n + 6) x y := by
  rw [rayI, ite_eq_left (by omega)]; congr 1; omega
theorem rayI_U (n : ℤ) : rayI (4 * n + 13) x y = RB (2 * n + 6) x y := by
  rw [rayI, ite_eq_right (by omega)]; congr 1; omega
theorem rayI_V (n : ℤ) : rayI (4 * n + 14) x y = RA (2 * n + 7) x y := by
  rw [rayI, ite_eq_left (by omega)]; congr 1; omega
theorem rayI_W (n : ℤ) : rayI (4 * n + 15) x y = RB (2 * n + 7) x y := by
  rw [rayI, ite_eq_right (by omega)]; congr 1; omega

/-- The rays with the centres `0, …, 4`, as a formal sum. -/
def lowRays : FS :=
  inv (coW (ra 0 3)) ++ inv (coW (rb 0 3)) ++ inv (coW (ra 1 3)) ++ inv (coW (rb 1 3)) ++
  inv (coW (ra 2 3)) ++ inv (coW (rb 2 3)) ++ inv (coW (ra 3 3)) ++ inv (coW (rb 3 3)) ++
  inv (coW (ra 4 3)) ++ inv (coW (rb 4 3))

theorem rayI_low (hx : 0 ≤ x) (h : x < y) (k : ℤ) (hk : k ≤ 5) :
    rayI (2 * k) x y = pc (ra k 3) x y ∧ rayI (2 * k + 1) x y = pc (rb k 3) x y := by
  constructor
  · rw [rayI, ite_eq_left (by omega), show 2 * k / 2 = k by omega, RA_eq hx h (n := 3) (by push_cast; omega)]
  · rw [rayI, ite_eq_right (by omega), show (2 * k + 1) / 2 = k by omega,
      RB_eq hx h (n := 3) (by push_cast; omega)]

/-- The rays `𝗋₀, …, 𝗋₉` as a formal sum. -/
theorem sum_low_rays (hx : 0 ≤ x) (h : x < y) (n : ℤ) :
    ∑ i ∈ Icc 0 9, rayI i x y = eval n lowRays x y := by
  have e := fun k hk => rayI_low hx h k hk
  have h0 := e 0 (by norm_num); have h1 := e 1 (by norm_num); have h2 := e 2 (by norm_num)
  have h3 := e 3 (by norm_num); have h4 := e 4 (by norm_num)
  norm_num at h0 h1 h2 h3 h4
  have hI : Icc (0 : ℤ) 9 = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9} := by decide
  rw [hI]
  simp only [lowRays, eval_append, eval_coW, ← h0.1, ← h0.2, ← h1.1, ← h1.2, ← h2.1, ← h2.2, ← h3.1,
    ← h3.2, ← h4.1, ← h4.2]
  rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_singleton]
  ring

/-- The tails with the centres `0, …, 4`, as a formal sum. -/
def lowTails : FS := tlFS 0 ++ tlFS 1 ++ tlFS 2 ++ tlFS 3 ++ tlFS 4

theorem sum_low_tails (n : ℤ) : ∑ k ∈ Icc 0 4, tlInv noQ k x y = eval n lowTails x y := by
  have hI : Icc (0 : ℤ) 4 = {0, 1, 2, 3, 4} := by decide
  rw [hI]
  simp only [lowTails, eval_append, eval_tlFS]
  rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_singleton]
  ring

/-- The heads `λ₁₀` and `λ₁₁` minus the rays with centre `5`. -/
def d10 : FS := inv (coW (lam 10)) ++ smul (-1) (inv (coW (ra 5 3)))
@[inherit_doc d10] def d11 : FS := inv (coW (lam 11)) ++ smul (-1) (inv (coW (rb 5 3)))

theorem pc_lam10 (hx : 0 ≤ x) (h : x < y) (n : ℤ) : pc (lam 10) x y = rayI 10 x y + eval n d10 x y := by
  have := (rayI_low hx h 5 le_rfl).1
  norm_num at this
  rw [this, d10, eval_append, eval_smul, eval_coW, eval_coW]; ring

theorem pc_lam11 (hx : 0 ≤ x) (h : x < y) (n : ℤ) : pc (lam 11) x y = rayI 11 x y + eval n d11 x y := by
  have := (rayI_low hx h 5 le_rfl).2
  norm_num at this
  rw [this, d11, eval_append, eval_smul, eval_coW, eval_coW]; ring

theorem allCo_inv10 : allCo inv10 = true := by decide

/-- **Lemma `A1:lowcentres`:** `[𝓑₁₀]` is the sum of the rays and tails with the centres `0, …, 4` minus
`δ`, where `δ` is the sum `A1:smalldelta`. -/
def deltaFS : FS := [(1, 0, 5), (1, 0, 7), (1, 1, 9), (1, 2, 8), (1, 0, co 10), (-1, 0, 8), (-1, 1, 7),
  (-1, 2, 5)]

set_option maxRecDepth 100000 in
@[inherit_doc deltaFS]
theorem low_centres (hx : 0 ≤ x) (h : x < y) (n : ℤ) : eval 0 inv10 x y =
    ∑ k ∈ Icc 0 4, tlInv noQ k x y + ∑ i ∈ Icc 0 9, rayI i x y - eval n deltaFS x y := by
  rw [sum_low_rays hx h n, sum_low_tails n, eval_of_allCo allCo_inv10 0 n]
  have := eval_eq_zero (n := n) (F := inv10 ++ smul (-1) lowTails ++ smul (-1) lowRays ++ deltaFS)
    (by decide) hx (by omega : 0 ≤ y)
  simp only [eval_append, eval_smul] at this
  linarith

set_option maxRecDepth 100000 in
/-- The induction in the proof of Lemma `A1:gamma`: the boundary `𝓑₁₀` and the heads
`λ₁₀, …, λ_{4g+11}` compared with the rays `𝗋₀, …, 𝗋_{4g+11}` and the tails with the centres `0, …, 4`. -/
theorem sum_lam (hx : 0 ≤ x) (h : x < y) (g : ℕ) :
    eval 0 inv10 x y + ∑ i ∈ Icc 10 (4 * (g : ℤ) + 11), pc (lam i) x y =
      ∑ k ∈ Icc 0 4, tlInv noQ k x y + ∑ i ∈ Icc 0 (4 * (g : ℤ) + 11), rayI i x y +
        eval g [(-1, 0, S), (-1, 0, T)] x y := by
  have hy : 0 ≤ y := by omega
  induction g with
  | zero =>
    rw [low_centres hx h 0]
    rw [show 4 * ((0 : ℕ) : ℤ) + 11 = 9 + 1 + 1 by norm_num, Icc_eq_snoc 0 _ (by norm_num),
      Icc_eq_snoc 0 _ (by norm_num), Icc_eq_snoc 10 _ (by norm_num), Icc_eq_snoc 10 _ (by norm_num),
      Icc_eq_zero 10 9 (by norm_num)]
    norm_num only
    rw [pc_lam10 hx h 0, pc_lam11 hx h 0]
    have := eval_eq_zero (n := 0) (F := fixed (smul (-1) deltaFS ++ d10 ++ d11 ++
      [(1, 0, S), (1, 0, T)])) (by decide) hx hy
    rw [eval_fixed] at this
    simp only [eval_append, eval_smul, eval_cons, eval_nil] at this ⊢
    linarith
  | succ g ih =>
    rw [sum_group 10 g (by omega), sum_group 0 g (by omega), lam_T, lam_U, lam_V, lam_W,
      pc_lamT g hx h, pc_lamU g hx h, pc_lamV g hx h, pc_lamW g hx h, rayI_T, rayI_U, rayI_V, rayI_W,
      ← add_assoc, ih]
    have := eval_eq_zero (n := g) (F := dT ++ dU ++ dV ++ dW ++ [(-1, 0, S), (-1, 0, T)] ++
      smul (-1) (shift [(-1, 0, S), (-1, 0, T)])) (by decide) hx hy
    rw [eval_append, eval_smul, eval_shift] at this
    simp only [eval_append] at this
    push_cast
    linarith

/-! ### Comparison with the reference system -/

theorem tlInv_reflect (k : ℤ) : tlInv noQ k (m - y) (m - x) = tlInv noQ (m - k) x y := by
  have h : ∀ a b a' b' : ℤ, m - a = b' → m - b = a' → pr a b (m - y) (m - x) = pr a' b' x y := by
    intro a b a' b' h1 h2
    unfold pr; congr 1; apply propext; omega
  unfold tlInv
  simp only [noQ, Bool.false_eq_true, ite_false]
  rw [h (k - 1) k (m - k) (m - k + 1) (by ring) (by ring), h k (k + 1) (m - k - 1) (m - k) (by ring)
    (by ring), h (k - 1) (k + 1) (m - k - 1) (m - k + 1) (by ring) (by ring)]
  ring

/-- The indicator of the pairs `⟨k - 1, k + 1⟩` with `k ∈ Q`. -/
def shortPr (m ℓ : ℤ) (Q : ℤ → Bool) (x y : ℤ) : ℤ :=
  if y = x + 2 ∧ (ℓ ≤ x + 1 ∧ x + 1 ≤ m - 5) ∧ Q (x + 1) = true then 1 else 0

set_option linter.unnecessarySeqFocus false in
set_option linter.unusedTactic false in
theorem sum_tlInv (hxy : x < y) (Q : ℤ → Bool) : ∑ k ∈ Icc ℓ (m - 5), tlInv Q k x y =
    ∑ k ∈ Icc ℓ (m - 5), tlInv noQ k x y - 2 * shortPr m ℓ Q x y := by
  have : ∀ k, tlInv Q k x y = tlInv noQ k x y -
      if k = x + 1 then (if y = x + 2 ∧ Q (x + 1) = true then 2 else 0) else 0 := by
    intro k
    unfold tlInv pr
    simp only [noQ, Bool.false_eq_true, ite_false]
    by_cases hk : k = x + 1
    · subst hk
      cases Q (x + 1) <;> simp <;> (split_ifs <;> omega)
    · cases Q k <;> simp [hk]; omega
  simp only [this]
  rw [sum_sub_distrib, sum_ite_eq']
  congr 1
  unfold shortPr
  simp only [mem_Icc]
  split_ifs <;> first | rfl | (exfalso; tauto)

/-- The inventory of an assembled family, compared with the reference system.  Here `A` and `B` are
the differences between the left (right) heads together with the left (right) boundary and the
rays and tails that they replace. -/
theorem asmInv_eq {I I' : ℤ → ℤ → ℤ} {hL hR : ℤ → List ℤ} {Q : ℤ → Bool} {A B : ℤ}
    (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ m) (hℓ : 0 ≤ ℓ) (hm : ℓ + 4 ≤ m)
    (hA : I x y + ∑ i ∈ Icc (2 * ℓ) m, pc (hL i) x y =
      ∑ k ∈ Icc 0 (ℓ - 1), tlInv noQ k x y + ∑ i ∈ Icc 0 m, rayI i x y + A)
    (hB : I' (m - y) (m - x) + ∑ i ∈ Icc 10 m, pc (hR i) (m - y) (m - x) =
      ∑ k ∈ Icc 0 4, tlInv noQ k (m - y) (m - x) + ∑ i ∈ Icc 0 m, rayI i (m - y) (m - x) + B) :
    asmInv m ℓ I I' hL hR Q x y = 2 + A + B - 2 * shortPr m ℓ Q x y := by
  unfold asmInv
  rw [hA, hB, sum_tlInv hxy]
  have h1 := ray_reference hx hxy hy
  have h2 := tail_reference hx hxy hy
  have h3 := sum_Icc_split (fun k => tlInv noQ k x y) (a := 0) (b := ℓ - 1) (c := m) (by omega)
    (by omega)
  have h4 := sum_Icc_split (fun k => tlInv noQ k x y) (a := ℓ) (b := m - 5) (c := m) (by omega)
    (by omega)
  have h5 : ∑ k ∈ Icc 0 4, tlInv noQ k (m - y) (m - x) = ∑ k ∈ Icc (m - 4) m, tlInv noQ k x y := by
    simp only [tlInv_reflect]
    rw [sum_Icc_reflect (fun k => tlInv noQ k x y), sub_zero]
  rw [show ℓ - 1 + 1 = ℓ by ring] at h3
  rw [show m - 5 + 1 = m - 4 by ring] at h4
  rw [h5]
  have h6 : (if 3 ≤ y - x then (0 : ℤ) else 2) + (if 3 ≤ y - x then 2 else 0) = 2 := by
    split_ifs <;> rfl
  change ∑ k ∈ Icc 0 m, tlInv noQ k x y = _ at h2
  linarith

/-! ### Replacement of prefixes -/

/-- The word `λ_i` after the replacement of its prefix `old` by `new`; the letters `T, U, …` belong to the
group of `4n + 12`. -/
def repl (i : ℤ) (n : ℤ) (p : List Let × List Let) : List ℤ :=
  p.2.map (Let.val n) ++ (lam i).drop p.1.length

/-- The new prefix has distinct letters, all of which occur in the old one, and the same first and last
letter. -/
def replOk (p : List Let × List Let) : Bool :=
  decide p.2.Nodup && p.2.all (fun a => decide (a ∈ p.1)) && decide (p.2.head? = p.1.head?) &&
    decide (p.2.getLast? = p.1.getLast?) && !p.1.isEmpty

/-- The change of the inventory by a replacement. -/
def chg (p : List Let × List Let) : FS := inv p.2 ++ smul (-1) (inv p.1)

section Repl

variable {i n : ℤ} {p : List Let × List Let}

theorem repl_split (hp : p.1.map (Let.val n) <+: lam i) :
    ∃ q, lam i = p.1.map (Let.val n) ++ q ∧ repl i n p = p.2.map (Let.val n) ++ q := by
  obtain ⟨q, hq⟩ := hp
  refine ⟨q, hq.symm, ?_⟩
  rw [repl, ← hq]
  congr 1
  rw [List.drop_append, List.drop_eq_nil_of_le (by simp)]
  simp

/-- **Lemma `A1:prefix`** for heads: the replacement of a prefix gives a head at the same start with the
same centre. -/
theorem isHead_repl (hi : 10 ≤ i) (hp : p.1.map (Let.val n) <+: lam i) (hok : replOk p = true) :
    IsHead i (i / 2) (repl i n p) ∧ ∀ u ∈ repl i n p, u ∈ lam i := by
  obtain ⟨q, h1, h2⟩ := repl_split hp
  have hH := isHead_lam hi
  unfold replOk at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true'] at hok
  obtain ⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩ := hok
  have hne : p.1 ≠ [] := by rintro h; simp [h] at a5
  have hne2 : p.2 ≠ [] := by
    intro h; rw [h] at a3
    cases hp1 : p.1 with
    | nil => exact hne hp1
    | cons a l => rw [hp1] at a3; simp at a3
  have hnd := hH.nodup
  rw [h1] at hnd
  obtain ⟨b1, b2, b3⟩ := List.nodup_append.1 hnd
  have hsub : ∀ u ∈ p.2.map (Let.val n), u ∈ p.1.map (Let.val n) := by
    intro u hu
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hu
    exact List.mem_map_of_mem (a2 a ha)
  have hmem : ∀ u ∈ repl i n p, u ∈ lam i := by
    intro u hu
    rw [h2] at hu; rw [h1]
    rcases List.mem_append.1 hu with hu | hu
    · exact List.mem_append_left _ (hsub u hu)
    · exact List.mem_append_right _ hu
  have hn2 : (repl i n p).Nodup := by
    rw [h2]
    refine List.nodup_append.2 ⟨?_, b2, fun a ha b hb => b3 a (hsub a ha) b hb⟩
    exact List.Nodup.map_on (fun a ha b hb hab =>
      List.inj_on_of_nodup_map b1 (a2 a ha) (a2 b hb) hab) a1
  have hhead : (repl i n p).head? = some i := by
    rw [h2, List.head?_append_of_ne_nil _ (by simpa using hne2), List.head?_map, a3, ← List.head?_map,
      ← List.head?_append_of_ne_nil (l₂ := q) _ (by simpa using hne), ← h1, hH.head]
  refine ⟨⟨hhead, ?_, hn2, fun u hu => ?_, fun h => hH.below (hmem _ h), fun h => hH.above (hmem _ h),
    hH.below_nonneg, hH.above_lt⟩, hmem⟩
  · rw [← hH.last, h2, h1]
    cases q with
    | nil => simp only [List.append_nil, List.getLast?_map, a4]
    | cons c q =>
      rw [List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_append_of_ne_nil _ (by simp)]
  · have h3 := (mem_lam hi u).1 (hmem u (List.mem_of_mem_tail hu))
    have h4 : u ≠ i := by
      rintro rfl
      cases hw : repl u n p with
      | nil => rw [hw] at hu; simp at hu
      | cons a l =>
        rw [hw] at hu hhead hn2
        simp only [List.head?_cons, Option.some.injEq] at hhead
        subst hhead
        exact (List.nodup_cons.1 hn2).1 hu
    omega

theorem pc_repl (hp : p.1.map (Let.val n) <+: lam i) (hok : replOk p = true) :
    pc (repl i n p) x y = pc (lam i) x y + eval n (chg p) x y := by
  obtain ⟨q, h1, h2⟩ := repl_split hp
  unfold replOk at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true'] at hok
  obtain ⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩ := hok
  have hne : p.1 ≠ [] := by rintro h; simp [h] at a5
  have hl : (p.1.map (Let.val n)).getLast? = some ((p.1.getLast hne).val n) := by
    rw [List.getLast?_map, List.getLast?_eq_some_getLast hne]; rfl
  have hl2 : (p.2.map (Let.val n)).getLast? = some ((p.1.getLast hne).val n) := by
    rw [List.getLast?_map, a4, List.getLast?_eq_some_getLast hne]; rfl
  rw [h1, h2, pc_append_of_last hl, pc_append_of_last hl2, chg, eval_append, eval_smul, eval_inv,
    eval_inv]
  ring

/-- If also every letter of the old prefix occurs in the new one, the letters are those of `λ_i`. -/
theorem mem_repl_of_mem (hp : p.1.map (Let.val n) <+: lam i) (h : ∀ a ∈ p.1, a ∈ p.2) {u : ℤ}
    (hu : u ∈ lam i) : u ∈ repl i n p := by
  obtain ⟨q, h1, h2⟩ := repl_split hp
  rw [h1] at hu; rw [h2]
  rcases List.mem_append.1 hu with hu | hu
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hu
    exact List.mem_append_left _ (List.mem_map_of_mem (h a ha))
  · exact List.mem_append_right _ hu

theorem prefix_trans {old long : List Let} (h : old <+: long)
    (hp : long.map (Let.val n) <+: lam i) : old.map (Let.val n) <+: lam i :=
  (h.map _).trans hp

end Repl

end Eppdc.Large
