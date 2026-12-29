module

public import Eppdc.Large.Sym
public import Eppdc.Large.AssembleFlex

/-!
# Boundaries given by tables

A boundary is given by a list of groups.  A group is a list of alternatives, and an alternative is a list
of words for consecutive starts.  In every group an alternative is chosen independently.

* `prod gs`: the list of all choices, `bset gs`: the set of the resulting families.
* `bCheck`, `patCheck`: verified checkers for Definition `A1:boundary`.  The exchanges are checked on the
  pattern of the last letters, which is the same for all tables of the same size.
* `isWeakBoundary_of_check`, `isBoundary_of_check`.
-/

@[expose] public section

namespace Eppdc.Large

open Finset

/-- A list of groups of alternatives. -/
abbrev Groups := List (List (List (List ℕ)))

/-- All choices of one alternative in every group. -/
def prod {α : Type} : List (List (List α)) → List (List α)
  | [] => [[]]
  | g :: gs => g.flatMap fun a => (prod gs).map (a ++ ·)

theorem mem_prod_cons {α : Type} {g : List (List α)} {gs : List (List (List α))} {M : List α} :
    M ∈ prod (g :: gs) ↔ ∃ a ∈ g, ∃ N ∈ prod gs, M = a ++ N := by
  simp only [prod, List.mem_flatMap, List.mem_map]
  exact ⟨fun ⟨a, ha, N, hN, e⟩ => ⟨a, ha, N, hN, e.symm⟩, fun ⟨a, ha, N, hN, e⟩ => ⟨a, ha, N, hN, e.symm⟩⟩

theorem mem_prod_map {α β : Type} (f : α → β) (gs : List (List (List α))) (L : List β) :
    L ∈ prod (gs.map fun g => g.map fun a => a.map f) ↔ ∃ M ∈ prod gs, L = M.map f := by
  induction gs generalizing L with
  | nil => simp [prod]
  | cons g gs ih =>
    rw [List.map_cons, mem_prod_cons]
    constructor
    · rintro ⟨_, ha, N, hN, rfl⟩
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ha
      obtain ⟨M, hM, rfl⟩ := (ih N).1 hN
      exact ⟨a ++ M, mem_prod_cons.2 ⟨a, by assumption, M, hM, rfl⟩, by rw [List.map_append]⟩
    · rintro ⟨M, hM, rfl⟩
      obtain ⟨a, ha, N, hN, rfl⟩ := mem_prod_cons.1 hM
      exact ⟨_, List.mem_map_of_mem ha, _, (ih _).2 ⟨N, hN, rfl⟩, by rw [List.map_append]⟩

/-- The word with the same letters over `ℤ`. -/
def castW (w : List ℕ) : List ℤ := w.map (fun k : ℕ => (k : ℤ))

/-- The family of words at the starts `0⁻, 1⁻, …` given by a list. -/
def toFam (M : List (List ℕ)) (i : ℤ) : List ℤ := castW ((M[i.toNat]?).getD [])

/-- The set of families given by a list of groups. -/
def bset (gs : Groups) : Set (ℤ → List ℤ) := {β | ∃ M ∈ prod gs, β = toFam M}

theorem toFam_natCast (M : List (List ℕ)) {i : ℕ} (hi : i < M.length) :
    toFam M i = castW M[i] := by
  unfold toFam; rw [Int.toNat_natCast, List.getElem?_eq_getElem hi]; rfl

theorem sum_toFam (M : List (List ℕ)) (f : List ℤ → ℤ) :
    ∑ i ∈ Ico 0 (M.length : ℤ), f (toFam M i) = (M.map fun w => f (castW w)).sum := by
  have h1 : ∑ i ∈ Ico 0 (M.length : ℤ), f (toFam M i) = ∑ i ∈ range M.length, f (toFam M i) := by
    refine sum_nbij' (fun i => i.toNat) (fun i => (i : ℤ)) ?_ ?_ ?_ ?_ ?_
    all_goals simp only [mem_Ico, mem_range]
    · intro i hi; omega
    · intro i hi; omega
    · intro i hi; omega
    · intro i hi; omega
    · intro i hi; rw [Int.toNat_of_nonneg hi.1]
  rw [h1]
  induction M using List.reverseRecOn with
  | nil => rfl
  | append_singleton M w ih =>
    rw [List.length_append, List.length_singleton, sum_range_succ, List.map_append, List.sum_append]
    have h2 : ∑ i ∈ range M.length, f (toFam (M ++ [w]) i) = ∑ i ∈ range M.length, f (toFam M i) := by
      refine sum_congr rfl fun i hi => ?_
      have hi := mem_range.1 hi
      rw [toFam_natCast _ (by simp; omega), toFam_natCast _ hi, List.getElem_append_left hi]
    have h3 : ∑ i ∈ Ico 0 (M.length : ℤ), f (toFam M i) = ∑ i ∈ range M.length, f (toFam M i) := by
      refine sum_nbij' (fun i => i.toNat) (fun i => (i : ℤ)) ?_ ?_ ?_ ?_ ?_
      all_goals simp only [mem_Ico, mem_range]
      · intro i hi; omega
      · intro i hi; omega
      · intro i hi; omega
      · intro i hi; omega
      · intro i hi; rw [Int.toNat_of_nonneg hi.1]
    rw [h2, ih h3, toFam_natCast _ (by simp)]
    simp

/-! ### The checker for the words -/

/-- The first letter is greater than all others, and the letters are distinct. -/
def wordOk : List ℕ → Bool
  | [] => false
  | a :: l => l.all (fun b => Nat.blt b a) && decide l.Nodup

/-- The first letters of the words are `s, s + 1, …` in all choices, and all words pass `wordOk`. -/
def headsOk : ℕ → Groups → ℕ → Bool
  | s, [], e => Nat.beq s e
  | s, g :: gs, e =>
    g.all (fun a => decide (a.map (fun w => w.headD 0) = List.range' s (g.headD []).length) &&
      a.all wordOk) && headsOk (s + (g.headD []).length) gs e

/-- The words of an alternative as symbolic words. -/
def symW (a : List (List ℕ)) : List (List Let) := a.map fun w => w.map fun k => co (Int.ofNat k)

/-- All alternatives of a group have the same inventory. -/
def groupInvOk (g : List (List (List ℕ))) : Bool :=
  g.all fun a => vanish none (invs (symW a) ++ smul (-1) (invs (symW (g.headD []))))

/-- The words of the first alternatives of all groups. -/
def firsts : Groups → FS
  | [] => []
  | g :: gs => invs (symW (g.headD [])) ++ firsts gs

/-- The checker for the words of an `ℓ`-boundary with inventory `I`. -/
def bCheck (ℓ : ℕ) (gs : Groups) (I : FS) : Bool :=
  headsOk 0 gs (2 * ℓ) && gs.all groupInvOk && vanish none (firsts gs ++ smul (-1) I)

theorem headsOk_spec {s e : ℕ} {gs : Groups} (h : headsOk s gs e = true) {M : List (List ℕ)}
    (hM : M ∈ prod gs) : M.map (fun w => w.headD 0) = List.range' s (e - s) ∧ s ≤ e ∧
      ∀ w ∈ M, wordOk w = true := by
  induction gs generalizing s M with
  | nil =>
    simp only [prod, List.mem_singleton] at hM
    subst hM
    have : s = e := Nat.eq_of_beq_eq_true h
    subst this
    simp
  | cons g gs ih =>
    obtain ⟨a, ha, N, hN, rfl⟩ := mem_prod_cons.1 hM
    rw [headsOk, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨h1, h2, h3⟩ := ih h.2 hN
    have h4 := h.1 a ha
    rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h4
    refine ⟨?_, by omega, fun w hw => ?_⟩
    · rw [List.map_append, h4.1, h1, List.range'_append_1]
      congr 1; omega
    · rcases List.mem_append.1 hw with hw | hw
      · exact h4.2 w hw
      · exact h3 w hw

theorem eval_symW (a : List (List ℕ)) (n x y : ℤ) :
    eval n (invs (symW a)) x y = (a.map fun w => pc (castW w) x y).sum := by
  rw [eval_invs, symW, List.map_map]
  congr 1
  refine List.map_congr_left fun w _ => ?_
  simp only [Function.comp_apply, List.map_map]
  rfl

theorem eval_firsts {gs : Groups} (h : gs.all groupInvOk = true) {M : List (List ℕ)}
    (hM : M ∈ prod gs) {x y : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (M.map fun w => pc (castW w) x y).sum = eval 0 (firsts gs) x y := by
  induction gs generalizing M with
  | nil =>
    simp only [prod, List.mem_singleton] at hM
    subst hM; rfl
  | cons g gs ih =>
    obtain ⟨a, ha, N, hN, rfl⟩ := mem_prod_cons.1 hM
    rw [List.all_cons, Bool.and_eq_true] at h
    have h1 := h.1
    unfold groupInvOk at h1
    rw [List.all_eq_true] at h1
    have h2 := eval_eq_zero (n := 0) (h1 a ha) hx hy
    rw [eval_append, eval_smul, eval_symW] at h2
    rw [List.map_append, List.sum_append, ih h.2 hN, firsts, eval_append]
    linarith

/-! ### The checker for the last letters -/

/-- The positions at which two lists of last letters differ. -/
def diffs (L L' : List ℕ) : List (ℕ × ℕ) := (L.zip L').filter fun p => !Nat.beq p.1 p.2

/-- The exchanges between `L` and the members of `Ls`. -/
def exchs (Ls : List (List ℕ)) (L : List ℕ) : List (ℕ × ℕ) :=
  Ls.flatMap fun L' => match diffs L L' with
    | [(u, w), (w', u')] => if Nat.beq u u' && Nat.beq w w' then [(u, w), (w, u)] else []
    | _ => []

/-- The vertices that are reached from `R` by at most `n` rounds of exchanges. -/
def reach (E : List (ℕ × ℕ)) : ℕ → List ℕ → List ℕ
  | 0, R => R
  | n + 1, R => reach E n (R ++ (E.filter fun e => R.contains e.1 && !R.contains e.2).map Prod.snd)

/-- The checker for the last letters: the numbers of words that end at a vertex, and the
connectedness of the vertices in `X` by exchanges. -/
def patCheck (ℓ : ℕ) (X : List ℕ) (P : List (List (List ℕ))) : Bool :=
  (prod P).all fun L => decide (L.length = 2 * ℓ) && L.all (fun a => Nat.ble a ℓ) &&
    (List.range (ℓ + 1)).all (fun v => decide (L.count v = if v ≤ ℓ - 2 then 2 else 1)) &&
    (let R := reach (exchs (prod P) L) (ℓ + 1) [0]; X.all fun v => R.contains v)

/-- The last letters of the words. -/
def lasts (gs : Groups) : List (List (List ℕ)) :=
  gs.map fun g => g.map fun a => a.map fun w => w.getLastD 0

theorem diffs_nil {L L' : List ℕ} (hl : L.length = L'.length) (h : diffs L L' = []) : L = L' := by
  induction L generalizing L' with
  | nil => cases L' with
    | nil => rfl
    | cons b L' => simp at hl
  | cons a L ih =>
    cases L' with
    | nil => simp at hl
    | cons b L' =>
      unfold diffs at h ih
      rw [List.zip_cons_cons, List.filter_cons] at h
      split_ifs at h with h1
      have h2 : a = b := by
        simp only [Bool.not_eq_true', Bool.not_eq_false] at h1
        exact Nat.eq_of_beq_eq_true h1
      rw [h2, ih (by simpa using hl) h]

theorem diffs_one {L L' : List ℕ} (hl : L.length = L'.length) {u w : ℕ}
    (h : diffs L L' = [(u, w)]) : ∃ b : ℕ, L[b]? = some u ∧ L'[b]? = some w ∧
      ∀ i, i ≠ b → L'[i]? = L[i]? := by
  induction L generalizing L' with
  | nil => simp [diffs] at h
  | cons a L ih =>
    cases L' with
    | nil => simp at hl
    | cons b L' =>
      have hl : L.length = L'.length := by simpa using hl
      unfold diffs at h ih
      rw [List.zip_cons_cons, List.filter_cons] at h
      split_ifs at h with h1
      · obtain ⟨h2, h3⟩ := List.cons.inj h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
        refine ⟨0, rfl, rfl, fun i hi => ?_⟩
        obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
        rw [diffs_nil hl h3]; rfl
      · have h2 : a = b := by
          simp only [Bool.not_eq_true', Bool.not_eq_false] at h1
          exact Nat.eq_of_beq_eq_true h1
        obtain ⟨c, h3, h4, h5⟩ := ih hl h
        refine ⟨c + 1, by simpa using h3, by simpa using h4, fun i hi => ?_⟩
        cases i with
        | zero => simp [h2]
        | succ i => simpa using h5 i (by omega)

theorem diffs_two {L L' : List ℕ} (hl : L.length = L'.length) {u w u' w' : ℕ}
    (h : diffs L L' = [(u, w), (w', u')]) : ∃ a b : ℕ, a ≠ b ∧ L[a]? = some u ∧ L'[a]? = some w ∧
      L[b]? = some w' ∧ L'[b]? = some u' ∧ ∀ i, i ≠ a → i ≠ b → L'[i]? = L[i]? := by
  induction L generalizing L' with
  | nil => simp [diffs] at h
  | cons a L ih =>
    cases L' with
    | nil => simp at hl
    | cons b L' =>
      have hl : L.length = L'.length := by simpa using hl
      have h0 := h
      unfold diffs at h ih
      rw [List.zip_cons_cons, List.filter_cons] at h
      split_ifs at h with h1
      · obtain ⟨h2, h3⟩ := List.cons.inj h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
        obtain ⟨c, h4, h5, h6⟩ := diffs_one hl h3
        refine ⟨0, c + 1, by omega, rfl, rfl, by simpa using h4, by simpa using h5, fun i hi hi' => ?_⟩
        obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
        simpa using h6 j (by omega)
      · have h2 : a = b := by
          simp only [Bool.not_eq_true', Bool.not_eq_false] at h1
          exact Nat.eq_of_beq_eq_true h1
        obtain ⟨c, d, h7, h3, h4, h5, h6, h8⟩ := ih hl h
        refine ⟨c + 1, d + 1, by omega, by simpa using h3, by simpa using h4, by simpa using h5,
          by simpa using h6, fun i hi hi' => ?_⟩
        cases i with
        | zero => simp [h2]
        | succ i => simpa using h8 i (by omega) (by omega)

theorem diffs_ne {L L' : List ℕ} {p : ℕ × ℕ} (h : p ∈ diffs L L') : p.1 ≠ p.2 := by
  have := (List.mem_filter.1 h).2
  intro e
  rw [e] at this
  simp at this

theorem getLast?_castW {w : List ℕ} (hw : w ≠ []) :
    (castW w).getLast? = some ((w.getLastD 0 : ℕ) : ℤ) := by
  unfold castW
  rw [List.getLast?_map]
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hw]; rfl

/-- The families of a list of groups that passes the checks form a boundary; `X` is the set of vertices
that are connected by exchanges. -/
theorem boundary_core {ℓ : ℕ} {X : List ℕ} {gs : Groups} {I : FS} (hℓ : 2 ≤ ℓ)
    (h1 : bCheck ℓ gs I = true) (h2 : patCheck ℓ X (lasts gs) = true) {β : ℤ → List ℤ}
    (hβ : β ∈ bset gs) :
    (∀ i, 0 ≤ i → i < 2 * (ℓ : ℤ) → (β i).head? = some i ∧ (β i).Nodup ∧
      ∀ u ∈ (β i).tail, 0 ≤ u ∧ u < i) ∧
    (∀ x y, 0 ≤ x → x < y → ∑ i ∈ Ico 0 (2 * (ℓ : ℤ)), pc (β i) x y = eval 0 I x y) ∧
    (∀ v, ∑ i ∈ Ico 0 (2 * (ℓ : ℤ)), lst (β i) v =
      if 0 ≤ v ∧ v ≤ (ℓ : ℤ) - 2 then 2 else if v = (ℓ : ℤ) - 1 ∨ v = ℓ then 1 else 0) ∧
    ∀ v ∈ X, Relation.ReflTransGen (BExch ℓ (bset gs) β) 0 v := by
  obtain ⟨M, hM, rfl⟩ := hβ
  unfold bCheck at h1
  simp only [Bool.and_eq_true] at h1
  obtain ⟨⟨a1, a2⟩, a3⟩ := h1
  have spec : ∀ N ∈ prod gs, N.length = 2 * ℓ ∧ (∀ i (hi : i < N.length), N[i].headD 0 = i) ∧
      ∀ w ∈ N, wordOk w = true := by
    intro N hN
    obtain ⟨b1, -, b3⟩ := headsOk_spec a1 hN
    have hl : N.length = 2 * ℓ := by simpa using congrArg List.length b1
    refine ⟨hl, fun i hi => ?_, b3⟩
    have := congrArg (fun l => l[i]?) b1
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some] at this
    rw [List.getElem?_range' (by omega)] at this
    simpa using this
  have hne : ∀ N ∈ prod gs, ∀ w ∈ N, w ≠ [] := by
    rintro N hN w hw rfl
    exact absurd ((spec N hN).2.2 _ hw) (by simp [wordOk])
  obtain ⟨hl, hh, hok⟩ := spec M hM
  have hl' : (M.length : ℤ) = 2 * ℓ := by rw [hl]; push_cast; ring
  have hlast : M.map (fun w => w.getLastD 0) ∈ prod (lasts gs) :=
    (mem_prod_map _ gs _).2 ⟨M, hM, rfl⟩
  unfold patCheck at h2
  rw [List.all_eq_true] at h2
  have h3 := h2 _ hlast
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h3
  obtain ⟨⟨⟨-, c1⟩, c2⟩, c3⟩ := h3
  refine ⟨fun i h0 hi => ?_, fun x y hx hxy => ?_, fun v => ?_, fun v hv => ?_⟩
  · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    have hj : j < M.length := by omega
    rw [toFam_natCast M hj]
    have hw := hok _ (List.getElem_mem hj)
    have hhj := hh j hj
    generalize M[j] = w at hw hhj
    cases w with
    | nil => simp [wordOk] at hw
    | cons a l =>
      simp only [wordOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hw
      have ha : a = j := by simpa using hhj
      subst ha
      have hlt : ∀ b ∈ l, b < a := fun b hb => by simpa using hw.1 b hb
      refine ⟨rfl, ?_, ?_⟩
      · refine List.Nodup.map (fun _ _ h => Int.ofNat_inj.1 h) (List.nodup_cons.2 ⟨fun h => ?_, hw.2⟩)
        exact absurd (hlt a h) (lt_irrefl a)
      · intro u hu
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 (show u ∈ l.map _ from hu)
        have := hlt b hb
        omega
  · rw [← hl', sum_toFam M fun w => pc w x y, eval_firsts a2 hM hx (by omega)]
    have := eval_eq_zero (n := 0) a3 hx (by omega : 0 ≤ y)
    rw [eval_append, eval_smul] at this
    linarith
  · rw [← hl', sum_toFam M fun w => lst w v]
    have e1 : (M.map fun w => lst (castW w) v).sum =
        ((M.map fun w => if ((w.getLastD 0 : ℕ) : ℤ) = v then (1 : ℤ) else 0)).sum := by
      congr 1
      refine List.map_congr_left fun w hw => ?_
      rw [lst, getLast?_castW (hne M hM w hw)]
      simp only [Option.some.injEq]
    rw [e1]
    by_cases hv : 0 ≤ v ∧ v ≤ ℓ
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hv.1
      have e2 := c2 k (List.mem_range.2 (by omega))
      have e3 : ∀ N : List (List ℕ), (N.map fun w => if ((w.getLastD 0 : ℕ) : ℤ) = k then (1 : ℤ) else 0).sum =
          (((N.map fun w => w.getLastD 0).count k : ℕ) : ℤ) := by
        intro N
        induction N with
        | nil => rfl
        | cons w N ih =>
          rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.count_cons]
          by_cases h : w.getLastD 0 = k
          · rw [ite_eq_left (by exact_mod_cast h), ite_eq_left (by simpa using h)]; push_cast; ring
          · rw [ite_eq_right (by exact_mod_cast h), ite_eq_right (by simpa using h)]; push_cast; ring
      rw [e3, e2]
      split_ifs <;> first | rfl | omega
    · have e2 : (M.map fun w => if ((w.getLastD 0 : ℕ) : ℤ) = v then (1 : ℤ) else 0) =
          M.map fun _ => (0 : ℤ) := by
        refine List.map_congr_left fun w hw => ?_
        have := c1 _ (List.mem_map_of_mem hw)
        have := Nat.le_of_ble_eq_true this
        rw [ite_eq_right (by omega)]
      rw [e2, ite_eq_right (by omega), ite_eq_right (by omega)]
      simp
  · -- the exchanges
    have key : ∀ e ∈ exchs (prod (lasts gs)) (M.map fun w => w.getLastD 0),
        BExch ℓ (bset gs) (toFam M) e.1 e.2 := by
      intro e he
      obtain ⟨L', hL', he⟩ := List.mem_flatMap.1 he
      obtain ⟨N, hN, rfl⟩ := (mem_prod_map _ gs _).1 hL'
      have hlN := (spec N hN).1
      have hfam : ∀ (N : List (List ℕ)), (∀ w ∈ N, w ≠ []) → ∀ (a u : ℕ),
          (N.map fun w => w.getLastD 0)[a]? = some u →
          a < N.length ∧ (toFam N a).getLast? = some (u : ℤ) := by
        intro N hneN a u h
        rw [List.getElem?_map] at h
        obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 h
        obtain ⟨ha, rfl⟩ := List.getElem?_eq_some_iff.1 hw
        exact ⟨ha, by rw [toFam_natCast N ha, getLast?_castW (hneN _ (List.getElem_mem ha))]⟩
      split at he
      · rename_i u w w' u' hd
        split_ifs at he with hc
        swap
        · simp at he
        simp only [Bool.and_eq_true] at hc
        obtain rfl := Nat.eq_of_beq_eq_true hc.1
        obtain rfl := Nat.eq_of_beq_eq_true hc.2
        obtain ⟨a, b, hab, d1, d2, d3, d4, d5⟩ := diffs_two (by simp [hl, hlN]) hd
        have huw : u ≠ w := diffs_ne (p := (u, w)) (by rw [hd]; simp)
        obtain ⟨p1, q1⟩ := hfam M (hne M hM) a u d1
        obtain ⟨p2, q2⟩ := hfam N (hne N hN) a w d2
        obtain ⟨p3, q3⟩ := hfam M (hne M hM) b w d3
        obtain ⟨p4, q4⟩ := hfam N (hne N hN) b u d4
        have hB : BExch ℓ (bset gs) (toFam M) u w := by
          refine ⟨by exact_mod_cast huw, toFam N, ⟨N, hN, rfl⟩, a, by omega, b, by omega, q1, q3, q2,
            q4, fun i h0 hi hia hib => ?_⟩
          obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le h0
          have hj : j < M.length := by omega
          have hj' : j < N.length := by omega
          have h5 := d5 j (by rintro rfl; exact hia rfl) (by rintro rfl; exact hib rfl)
          rw [toFam_natCast M hj, toFam_natCast N hj', getLast?_castW (hne _ hM _ (List.getElem_mem hj)),
            getLast?_castW (hne _ hN _ (List.getElem_mem hj'))]
          simp only [List.getElem?_map, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hj',
            Option.map_some, Option.some.injEq] at h5
          rw [h5]
        have hB' : BExch ℓ (bset gs) (toFam M) w u := hB.symm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact hB
        · exact hB'
      · simp at he
    have reachOk : ∀ (E : List (ℕ × ℕ)), (∀ e ∈ E, BExch ℓ (bset gs) (toFam M) e.1 e.2) →
        ∀ n R, (∀ v ∈ R, Relation.ReflTransGen (BExch ℓ (bset gs) (toFam M)) 0 ((v : ℕ) : ℤ)) →
        ∀ v ∈ reach E n R, Relation.ReflTransGen (BExch ℓ (bset gs) (toFam M)) 0 (v : ℤ) := by
      intro E hE n
      induction n with
      | zero => intro R hR v hv; exact hR v hv
      | succ n ih =>
        intro R hR v hv
        refine ih _ (fun z hz => ?_) v hv
        rcases List.mem_append.1 hz with hz | hz
        · exact hR z hz
        · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hz
          obtain ⟨he, hc⟩ := List.mem_filter.1 he
          rw [Bool.and_eq_true] at hc
          exact (hR e.1 (by simpa using hc.1)).tail (hE e he)
    exact reachOk _ key _ [0] (fun v hv => by rw [List.mem_singleton.1 hv]; exact .refl) v
      (by simpa using c3 v hv)

theorem bset_nonempty {gs : Groups}
    (h2 : gs.all (fun g => !g.isEmpty) = true) : (bset gs).Nonempty := by
  suffices ∃ M, M ∈ prod gs from ⟨_, this.choose, this.choose_spec, rfl⟩
  induction gs with
  | nil => exact ⟨[], by simp [prod]⟩
  | cons g gs ih =>
    rw [List.all_cons, Bool.and_eq_true] at h2
    obtain ⟨N, hN⟩ := ih h2.2
    cases g with
    | nil => simp at h2
    | cons a g => exact ⟨a ++ N, mem_prod_cons.2 ⟨a, by simp, N, hN, rfl⟩⟩

/-- The checks `bCheck` and `patCheck`, the latter for the vertices `0, …, ℓ - 2, ℓ`, imply that a list
of groups defines a boundary in the weak sense. -/
theorem isWeakBoundary_of_check {ℓ : ℕ} {gs : Groups} {I : FS} (hℓ : 2 ≤ ℓ)
    (h1 : bCheck ℓ gs I = true) (h0 : gs.all (fun g => !g.isEmpty) = true)
    (h2 : patCheck ℓ (List.range (ℓ - 1) ++ [ℓ]) (lasts gs) = true) :
    IsWeakBoundary ℓ (bset gs) (eval 0 I) where
  nonempty := bset_nonempty h0
  head β hβ i hi hi' := ((boundary_core hℓ h1 h2 hβ).1 i hi hi').1
  tail_lt β hβ i hi hi' := ((boundary_core hℓ h1 h2 hβ).1 i hi hi').2.2
  nodup β hβ i hi hi' := ((boundary_core hℓ h1 h2 hβ).1 i hi hi').2.1
  inv β hβ := (boundary_core hℓ h1 h2 hβ).2.1
  term β hβ := (boundary_core hℓ h1 h2 hβ).2.2.1
  conn β hβ := by
    have h3 := (boundary_core hℓ h1 h2 hβ).2.2.2
    have h4 : ∀ u : ℤ, (0 ≤ u ∧ u ≤ ℓ ∧ u ≠ ℓ - 1) →
        Relation.ReflTransGen (BExch ℓ (bset gs) β) 0 u := by
      intro u hu
      obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hu.1
      refine h3 k ?_
      simp only [List.mem_append, List.mem_range, List.mem_singleton]
      omega
    exact fun u w hu hw => (rtg_symm (fun _ _ h => h.symm) (h4 u hu)).trans (h4 w hw)

/-- The checks `bCheck` and `patCheck`, the latter for all vertices `0, …, ℓ`, imply that a list of
groups defines a boundary (Definition `A1:boundary`). -/
theorem isBoundary_of_check {ℓ : ℕ} {gs : Groups} {I : FS} (hℓ : 2 ≤ ℓ)
    (h1 : bCheck ℓ gs I = true) (h0 : gs.all (fun g => !g.isEmpty) = true)
    (h2 : patCheck ℓ (List.range (ℓ + 1)) (lasts gs) = true) :
    IsBoundary ℓ (bset gs) (eval 0 I) := by
  have h4 : ∀ β ∈ bset gs, ∀ u : ℤ, (0 ≤ u ∧ u ≤ ℓ) →
      Relation.ReflTransGen (BExch ℓ (bset gs) β) 0 u := by
    intro β hβ u hu
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hu.1
    exact (boundary_core hℓ h1 h2 hβ).2.2.2 k (List.mem_range.2 (by omega))
  have h5 : ∀ β ∈ bset gs, ∀ u w : ℤ, (0 ≤ u ∧ u ≤ ℓ) → (0 ≤ w ∧ w ≤ ℓ) →
      Relation.ReflTransGen (BExch ℓ (bset gs) β) u w := fun β hβ u w hu hw =>
    (rtg_symm (fun _ _ h => h.symm) (h4 β hβ u hu)).trans (h4 β hβ w hw)
  exact
  { nonempty := bset_nonempty h0
    head := fun β hβ i hi hi' => ((boundary_core hℓ h1 h2 hβ).1 i hi hi').1
    tail_lt := fun β hβ i hi hi' => ((boundary_core hℓ h1 h2 hβ).1 i hi hi').2.2
    nodup := fun β hβ i hi hi' => ((boundary_core hℓ h1 h2 hβ).1 i hi hi').2.1
    inv := fun β hβ => (boundary_core hℓ h1 h2 hβ).2.1
    term := fun β hβ => (boundary_core hℓ h1 h2 hβ).2.2.1
    conn := fun β hβ u w hu hw => h5 β hβ u w ⟨hu.1, hu.2.1⟩ ⟨hw.1, hw.2.1⟩
    conn_all := h5 }

end Eppdc.Large
