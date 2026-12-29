module

public import Eppdc.Compute.Flex
public import Eppdc.Systems.Terminal
public import Mathlib.Data.List.GetD

/-!
# Soundness of the checker

* `natGraph n c`: the ordered graph on `0, …, n - 1` in the natural order with the edge mask `c`.
* `sysOf n W`: the system encoded by the number `W`.
* `sysB_sound`: `sysB n c free (A, W) = true` implies that `sysOf n W` is a relaxed system on
  `natGraph n c` and that `A` encodes its terminal matching.
* `exists_sysCloses`: from matchings of numbers to exterior matchings of `natGraph n c`.
-/

@[expose] public section

namespace Eppdc.Compute

/-! ### Bits -/

theorem bit_eq (m i : ℕ) : bit m i = m.testBit i := by
  have h : bit m i = Nat.beq ((m >>> i) &&& 1) 1 := rfl
  rw [h, Nat.and_one_is_mod, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
  by_cases h' : m / 2 ^ i % 2 = 1
  · simp [h']
  · rw [natBeq_false h']; simp [h']

theorem testBit_one_shiftLeft (a i : ℕ) : (Nat.shiftLeft 1 a).testBit i = decide (a = i) := by
  change (1 <<< a).testBit i = _
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow]

theorem shiftLeft_one_inj {a b : ℕ} (h : Nat.shiftLeft 1 a = Nat.shiftLeft 1 b) : a = b := by
  have := congrArg (fun m => Nat.testBit m a) h
  simp only [testBit_one_shiftLeft] at this
  exact (show b = a by simpa using this).symm

theorem blt_iff {a b : ℕ} : Nat.blt a b = true ↔ a < b := by rw [Nat.blt_eq]

theorem edgeIdx_comm (u v : ℕ) : edgeIdx u v = edgeIdx v u := by
  unfold edgeIdx
  by_cases h : u < v
  · have h1 : Nat.blt u v = true := blt_iff.2 h
    have h2 : Nat.blt v u = false := by
      cases h' : Nat.blt v u
      · rfl
      · exact absurd (blt_iff.1 h') (by omega)
    rw [h1, h2]; rfl
  · by_cases h' : v < u
    · have h1 : Nat.blt v u = true := blt_iff.2 h'
      have h2 : Nat.blt u v = false := by
        cases h3 : Nat.blt u v
        · rfl
        · exact absurd (blt_iff.1 h3) (by omega)
      rw [h1, h2]; rfl
    · have : u = v := by omega
      rw [this]

theorem edgeIdx_of_lt {u v : ℕ} (h : u < v) : edgeIdx u v = v * (v - 1) / 2 + u := by
  unfold edgeIdx
  have h1 : Nat.blt u v = true := blt_iff.2 h
  rw [h1]; rfl

theorem tri_succ (v : ℕ) : (v + 1) * (v + 1 - 1) / 2 = v * (v - 1) / 2 + v := by
  have := Nat.triangle_succ v
  simpa using this

theorem tri_mono {v b : ℕ} (h : v ≤ b) : v * (v - 1) / 2 ≤ b * (b - 1) / 2 :=
  Nat.div_le_div_right (Nat.mul_le_mul h (by omega))

theorem edgeIdx_inj_of_lt {a b u v : ℕ} (h : a < b) (h' : u < v) (e : edgeIdx a b = edgeIdx u v) :
    a = u ∧ b = v := by
  rw [edgeIdx_of_lt h, edgeIdx_of_lt h'] at e
  have hbv : b = v := by
    rcases lt_trichotomy b v with h1 | h1 | h1
    · have := tri_mono (show b + 1 ≤ v from h1)
      rw [tri_succ] at this
      omega
    · exact h1
    · have := tri_mono (show v + 1 ≤ b from h1)
      rw [tri_succ] at this
      omega
  subst hbv
  exact ⟨by omega, rfl⟩

theorem edgeIdx_inj {a b u v : ℕ} (h : a ≠ b) (h' : u ≠ v) :
    edgeIdx a b = edgeIdx u v ↔ (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
  constructor
  · intro e
    rcases Nat.lt_or_gt_of_ne h with h1 | h1 <;> rcases Nat.lt_or_gt_of_ne h' with h2 | h2
    · exact .inl (edgeIdx_inj_of_lt h1 h2 e)
    · rw [edgeIdx_comm u v] at e
      exact .inr (edgeIdx_inj_of_lt h1 h2 e)
    · rw [edgeIdx_comm a b] at e
      exact .inr (edgeIdx_inj_of_lt h1 h2 e).symm
    · rw [edgeIdx_comm a b, edgeIdx_comm u v] at e
      exact .inl (edgeIdx_inj_of_lt h1 h2 e).symm
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact edgeIdx_comm _ _

/-! ### The graph -/

/-- The ordered graph on `0, …, n - 1` in the natural order with the edge mask `c`. -/
def natGraph (n c : ℕ) : OGraph ℕ where
  graph := { Adj := fun u v => u < n ∧ v < n ∧ u ≠ v ∧ c.testBit (edgeIdx u v) = true
             symm := ⟨fun _ _ h => ⟨h.2.1, h.1, h.2.2.1.symm, edgeIdx_comm _ _ ▸ h.2.2.2⟩⟩
             loopless := ⟨fun _ h => h.2.2.1 rfl⟩ }
  verts := Finset.range n
  rank := fun v => (v : ℤ)
  rank_injOn := fun _ _ _ _ h => Int.ofNat_inj.1 h
  adj_mem := fun _ _ h => ⟨Finset.mem_range.2 h.1, Finset.mem_range.2 h.2.1⟩

/-- The number of a start. -/
def startNum (s : Start ℕ) : ℕ := 2 * s.1 + s.2.toNat

/-- The system encoded by the number `W`. -/
def sysOf (n W : ℕ) (s : Start ℕ) : List ℕ := (words (Nat.mul 32 n) W).getD (startNum s) []

theorem startNum_injective : Function.Injective startNum := by
  rintro ⟨a, _ | _⟩ ⟨b, _ | _⟩ h <;> simp only [startNum, Bool.toNat_true, Bool.toNat_false] at h
  · rw [show a = b by omega]
  · omega
  · omega
  · rw [show a = b by omega]

/-! ### Words -/

theorem pathB_sound {n : ℕ} {w : List ℕ} : ∀ {vis : ℕ}, pathB n vis w = true →
    (∀ a ∈ w, a < n ∧ vis.testBit a = false) ∧ w.Nodup := by
  induction w with
  | nil => simp
  | cons a w ih =>
    intro vis h
    rw [pathB, bit_eq] at h
    cases h1 : vis.testBit a with
    | true => rw [h1] at h; exact absurd h (by simp)
    | false =>
      cases h2 : Nat.blt a n with
      | false => rw [h1, h2] at h; exact absurd h (by simp)
      | true =>
        rw [h1, h2] at h
        obtain ⟨i1, i2⟩ := ih h
        have hb : ∀ b, (Nat.lor vis (Nat.shiftLeft 1 a)).testBit b =
            (vis.testBit b || decide (a = b)) := fun b => by
          change (vis ||| Nat.shiftLeft 1 a).testBit b = _
          rw [Nat.testBit_or, testBit_one_shiftLeft]
        refine ⟨fun b hb' => ?_, List.nodup_cons.2 ⟨fun ha => ?_, i2⟩⟩
        · rcases List.mem_cons.1 hb' with rfl | hb'
          · exact ⟨blt_iff.1 h2, h1⟩
          · have := i1 b hb'
            rw [hb] at this
            exact ⟨this.1, by simpa using (Bool.or_eq_false_iff.1 this.2).1⟩
        · have := (i1 a ha).2
          rw [hb] at this
          simp at this

theorem testBit_edgeMask {w : List ℕ} (hw : w.Nodup) {u v : ℕ} (huv : u ≠ v) :
    (edgeMask w).testBit (edgeIdx u v) = true ↔ UsesEdge w u v := by
  induction w with
  | nil => simp [edgeMask]
  | cons a w ih =>
    match w with
    | [] => simp [edgeMask]
    | b :: l =>
      have hab : a ≠ b := by rintro rfl; simp at hw
      have e : edgeMask (a :: b :: l) =
        (Nat.shiftLeft 1 (edgeIdx a b)) ||| (edgeMask (b :: l)) := rfl
      rw [e, Nat.testBit_or, testBit_one_shiftLeft, usesEdge_cons_cons, ← ih hw.of_cons]
      simp only [Bool.or_eq_true, decide_eq_true_eq, edgeIdx_inj hab huv]
      tauto

theorem lastMask_eq {w : List ℕ} {v : ℕ} (h : w.getLast? = some v) :
    lastMask w = Nat.shiftLeft 1 v := by
  induction w with
  | nil => simp at h
  | cons a w ih =>
    match w with
    | [] => simp at h; rw [← h]; rfl
    | b :: l =>
      rw [List.getLast?_cons_cons] at h
      exact ih h

theorem armB_sound {n c : ℕ} {free : List ℕ} {s : Start ℕ} {w : List ℕ}
    (h : armB n free (startNum s) w = true)
    (hc : ∀ i, (edgeMask w).testBit i = true → c.testBit i = true) :
    IsPathFrom (natGraph n c) s.1 w ∧ w.Nodup ∧
      (startNum s ∉ free → IsArm (natGraph n c) s w) := by
  cases w with
  | nil => exact absurd h (by simp [armB])
  | cons a w =>
    rw [armB] at h
    cases h1 : Nat.beq a (Nat.shiftRight (startNum s) 1) with
    | false => rw [h1] at h; exact absurd h (by simp)
    | true =>
    cases h2 : pathB n 0 (a :: w) with
    | false => rw [h1, h2] at h; exact absurd h (by simp)
    | true =>
    rw [h1, h2] at h
    have ha : a = s.1 := by
      have := Nat.eq_of_beq_eq_true h1
      rw [this]
      change startNum s >>> 1 = s.1
      rw [Nat.shiftRight_eq_div_pow]
      obtain ⟨v, _ | _⟩ := s <;> simp only [startNum, Bool.toNat_true, Bool.toNat_false] <;> omega
    subst ha
    obtain ⟨p1, p2⟩ := pathB_sound h2
    have hch : ∀ w : List ℕ, (∀ a ∈ w, a < n) → w.Nodup →
        (∀ i, (edgeMask w).testBit i = true → c.testBit i = true) →
        w.IsChain (natGraph n c).graph.Adj := by
      intro w
      induction w with
      | nil => simp
      | cons a w ih =>
        match w with
        | [] => simp
        | b :: l =>
          intro h1 h2 h3
          have hab : a ≠ b := by rintro rfl; simp at h2
          have e : edgeMask (a :: b :: l) =
            (Nat.shiftLeft 1 (edgeIdx a b)) ||| (edgeMask (b :: l)) := rfl
          refine List.isChain_cons_cons.2 ⟨⟨h1 a (by simp), h1 b (by simp), hab, h3 _ ?_⟩,
            ih (fun x hx => h1 x (List.mem_cons_of_mem _ hx)) h2.of_cons fun i hi => h3 i ?_⟩
          · rw [e, Nat.testBit_or, testBit_one_shiftLeft]; simp
          · rw [e, Nat.testBit_or, hi]; simp
    have hchain := hch _ (fun a ha => (p1 a ha).1) p2 hc
    refine ⟨⟨rfl, hchain, p2⟩, p2, fun hf => ⟨rfl, hchain, p2, fun u hu => ?_⟩⟩
    have h3 : w.all (signB (startNum s) s.1) = true := by
      cases h3 : w.all (signB (startNum s) s.1) with
      | true => rfl
      | false =>
        rw [h3] at h
        have h4 : free.any (Nat.beq (startNum s)) = true := h
        obtain ⟨x, hx, hx'⟩ := List.any_eq_true.1 h4
        exact absurd (Nat.eq_of_beq_eq_true hx' ▸ hx) hf
    have h4 := List.all_eq_true.1 h3 u hu
    unfold signB at h4
    obtain ⟨v, _ | _⟩ := s
    · have e : Nat.beq (Nat.land (startNum (v, false)) 1) 1 = false := by
        refine natBeq_false ?_
        change startNum (v, false) &&& 1 ≠ 1
        rw [Nat.and_one_is_mod]; simp [startNum]
      rw [e] at h4
      have : u < v := blt_iff.1 h4
      rw [signOK_false]
      change (u : ℤ) < (v : ℤ)
      exact_mod_cast this
    · have e : Nat.beq (Nat.land (startNum (v, true)) 1) 1 = true := by
        have : Nat.land (startNum (v, true)) 1 = 1 := by
          change startNum (v, true) &&& 1 = 1
          rw [Nat.and_one_is_mod]; simp [startNum]
        rw [this]; rfl
      rw [e] at h4
      have : v < u := blt_iff.1 h4
      rw [signOK_true]
      change (v : ℤ) < (u : ℤ)
      exact_mod_cast this

theorem armsB_sound {n : ℕ} {free : List ℕ} {ws : List (List ℕ)} : ∀ {i : ℕ},
    armsB n free i ws = true → ∀ j < ws.length, armB n free (i + j) (ws.getD j []) = true := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    intro i h j hj
    rw [armsB] at h
    cases h1 : armB n free i w with
    | false => rw [h1] at h; exact absurd h (by simp)
    | true =>
      rw [h1] at h
      cases j with
      | zero => simpa using h1
      | succ j =>
        have := ih (i := i + 1) h j (by simpa using hj)
        rw [List.getD_cons_succ, show i + (j + 1) = i + 1 + j by omega]
        exact this

/-! ### Counting -/

set_option linter.unusedTactic false in
theorem twiceB_aux {c : ℕ} {l : List ℕ} : ∀ {o t m : ℕ} (cnt : ℕ → ℕ),
    (∀ i, o.testBit i = decide (1 ≤ cnt i)) → (∀ i, t.testBit i = decide (2 ≤ cnt i)) →
    (∀ i, m.testBit i = decide (3 ≤ cnt i)) → twiceB c o t m l = true →
    ∀ i, c.testBit i = decide (1 ≤ cnt i + l.countP fun e => e.testBit i) ∧
      (c.testBit i = true → cnt i + (l.countP fun e => e.testBit i) = 2) := by
  induction l with
  | nil =>
    intro o t m cnt ho ht hm h i
    rw [twiceB] at h
    cases h1 : Nat.beq o c with
    | false => rw [h1] at h; exact absurd h (by simp)
    | true =>
    cases h2 : Nat.beq t c with
    | false => rw [h1, h2] at h; exact absurd h (by simp)
    | true =>
    rw [h1, h2] at h
    have e1 := Nat.eq_of_beq_eq_true h1
    have e2 := Nat.eq_of_beq_eq_true h2
    have e3 : m = 0 := Nat.eq_of_beq_eq_true h
    subst e1 e3
    have ho := ho i
    have ht := ht i
    have hm := hm i
    rw [e2] at ht
    rw [Nat.zero_testBit] at hm
    refine ⟨by simpa using ho, fun h => ?_⟩
    rw [h] at ht
    have h5 := of_decide_eq_true ht.symm
    have h6 := of_decide_eq_false hm.symm
    simp only [List.countP_nil]
    omega
  | cons e l ih =>
    intro o t m cnt ho ht hm h i
    have := ih (o := o ||| e) (t := t ||| (o &&& e)) (m := m ||| (t &&& e))
      (fun i => cnt i + if e.testBit i then 1 else 0) ?_ ?_ ?_ h i
    · rw [List.countP_cons]
      have e' : cnt i + ((l.countP fun e => e.testBit i) + if e.testBit i = true then 1 else 0) =
        cnt i + (if e.testBit i = true then 1 else 0) + l.countP fun e => e.testBit i := by omega
      rw [e']
      exact this
    all_goals
      intro i
      simp only [Nat.testBit_or, Nat.testBit_and, ho, ht, hm]
      cases e.testBit i <;> simp <;> omega

/-- What the test `twiceB` says: every element that occurs is in `c`, and every element of `c`
occurs exactly twice. -/
theorem twiceB_sound {c : ℕ} {l : List ℕ} (h : twiceB c 0 0 0 l = true) :
    (∀ e ∈ l, ∀ i, e.testBit i = true → c.testBit i = true) ∧
      ∀ i, c.testBit i = true → (l.countP fun e => e.testBit i) = 2 := by
  have key := twiceB_aux (c := c) (l := l) (o := 0) (t := 0) (m := 0) (fun _ => 0)
    (by simp) (by simp) (by simp) h
  refine ⟨fun e he i hi => ?_, fun i hi => by simpa using (key i).2 hi⟩
  rw [(key i).1, decide_eq_true_eq]
  have := (List.countP_pos_iff (p := fun e : ℕ => e.testBit i)).2 ⟨e, he, hi⟩
  omega

theorem countP_eq_card_range (p : List ℕ → Bool) (ws : List (List ℕ)) :
    ws.countP p = ((Finset.range ws.length).filter fun i => p (ws.getD i []) = true).card := by
  induction ws using List.reverseRecOn with
  | nil => simp
  | append_singleton ws w ih =>
    rw [List.countP_append, ih, List.length_append, List.length_singleton, Finset.range_add_one,
      Finset.filter_insert]
    have h1 : (Finset.range ws.length).filter (fun i => p ((ws ++ [w]).getD i []) = true) =
        (Finset.range ws.length).filter fun i => p (ws.getD i []) = true := by
      refine Finset.filter_congr fun i hi => ?_
      rw [List.getD_append _ _ _ _ (Finset.mem_range.1 hi)]
    have h2 : (ws ++ [w]).getD ws.length [] = w := by simp
    rw [h1, h2]
    by_cases h : p w = true
    · simp [h]
    · simp [h]

theorem card_starts {n c : ℕ} {ws : List (List ℕ)} (hlen : ws.length = 2 * n)
    (p : List ℕ → Bool) :
    ((natGraph n c).starts.filter fun s => p (ws.getD (startNum s) []) = true).card =
      ws.countP p := by
  rw [countP_eq_card_range]
  refine Finset.card_bij (fun s _ => startNum s) (fun s hs => ?_)
    (fun _ _ _ _ h => startNum_injective h) (fun i hi => ?_)
  · rw [Finset.mem_filter] at hs ⊢
    refine ⟨?_, hs.2⟩
    have : s.1 < n := Finset.mem_range.1 (OGraph.mem_starts.1 hs.1)
    rw [Finset.mem_range, hlen]
    obtain ⟨v, _ | _⟩ := s <;> simp [startNum] at this ⊢ <;> omega
  · rw [Finset.mem_filter, Finset.mem_range, hlen] at hi
    have e : startNum (i / 2, decide (i % 2 = 1)) = i := by
      by_cases h : i % 2 = 1 <;> simp [startNum, h] <;> omega
    refine ⟨(i / 2, decide (i % 2 = 1)), ?_, e⟩
    rw [Finset.mem_filter, e]
    exact ⟨OGraph.mem_starts.2 (Finset.mem_range.2 (by omega)), hi.2⟩

/-! ### Systems -/

theorem cond_false_eq_true {a b : Bool} : cond a b false = true ↔ a = true ∧ b = true := by
  cases a <;> simp

/-- The test `wordsB` is sound. -/
theorem wordsB_sound {n c : ℕ} {free : List ℕ} {ws : List (List ℕ)}
    (h : wordsB n c free ws = true) :
    IsRelaxedSystem (natGraph n c) {s | startNum s ∈ free}
      (fun s => ws.getD (startNum s) []) ∧ ws.length = 2 * n ∧
      ∀ s ∈ (natGraph n c).starts, ∃ v, (ws.getD (startNum s) []).getLast? = some v := by
  unfold wordsB at h
  simp only [cond_false_eq_true] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hlen : ws.length = 2 * n := Nat.eq_of_beq_eq_true h1
  obtain ⟨e1, e2⟩ := twiceB_sound h3
  obtain ⟨-, t2⟩ := twiceB_sound h4
  have hnum : ∀ s ∈ (natGraph n c).starts, startNum s < ws.length := by
    intro s hs
    have : s.1 < n := Finset.mem_range.1 (OGraph.mem_starts.1 hs)
    rw [hlen]
    obtain ⟨v, _ | _⟩ := s <;> simp [startNum] at this ⊢ <;> omega
  have harm : ∀ s ∈ (natGraph n c).starts, _ := fun s hs => by
    have h5 := armsB_sound h2 (startNum s) (hnum s hs)
    rw [Nat.zero_add] at h5
    refine armB_sound (c := c) h5 (e1 _ (List.mem_map_of_mem ?_))
    rw [List.getD_eq_getElem _ _ (hnum s hs)]
    exact List.getElem_mem _
  have hlast : ∀ s ∈ (natGraph n c).starts,
      ∃ v, (ws.getD (startNum s) []).getLast? = some v := fun s hs => by
    have h6 := (harm s hs).1.1
    cases h7 : (ws.getD (startNum s) []) with
    | nil => rw [h7] at h6; simp at h6
    | cons a l => exact ⟨_, List.getLast?_eq_some_getLast (List.cons_ne_nil a l)⟩
  refine ⟨⟨fun s hs hf => (harm s hs).2.2 hf, fun s hs _ => (harm s hs).1, fun u v huv => ?_,
    fun v hv => ?_⟩, hlen, hlast⟩
  · have h8 := e2 _ huv.2.2.2
    rw [List.countP_map, ← card_starts (c := c) hlen] at h8
    rw [← h8]
    refine congrArg Finset.card (Finset.filter_congr fun s hs => ?_)
    exact (testBit_edgeMask (harm s hs).2.1 huv.2.2.1).symm
  · have hv' : v < n := Finset.mem_range.1 hv
    have h8 := t2 v (by
      change ((1 <<< n) - 1).testBit v = true
      rw [Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]; simpa using hv')
    rw [List.countP_map, ← card_starts (c := c) hlen] at h8
    rw [← h8]
    refine congrArg Finset.card (Finset.filter_congr fun s hs => ?_)
    obtain ⟨w, hw⟩ := hlast s hs
    rw [hw, Function.comp_apply, lastMask_eq hw, testBit_one_shiftLeft]
    simp

/-! ### Ports -/

/-- The port of a start. -/
def portOf (s : Start ℕ) : ℕ := 8 * startNum s

/-- The start of a port. -/
def startOf (p : ℕ) : Start ℕ := (p / 16, decide (p / 8 % 2 = 1))

@[simp] theorem startOf_portOf (s : Start ℕ) : startOf (portOf s) = s := by
  obtain ⟨v, _ | _⟩ := s
  · refine Prod.ext ?_ (decide_eq_false_iff_not.2 ?_) <;>
      simp only [startOf, portOf, startNum, Bool.toNat_false] <;> omega
  · refine Prod.ext ?_ (decide_eq_true_iff.2 ?_) <;>
      simp only [startOf, portOf, startNum, Bool.toNat_true] <;> omega

theorem portOf_injective : Function.Injective portOf :=
  Function.LeftInverse.injective startOf_portOf

theorem mem_portsFrom {k : ℕ} : ∀ {i p : ℕ},
    p ∈ portsFrom k i ↔ ∃ j, i ≤ j ∧ j < i + k ∧ p = 8 * j := by
  induction k with
  | zero => intro i p; simp [portsFrom]; intros; omega
  | succ k ih =>
    intro i p
    rw [portsFrom, List.mem_cons, ih]
    change p = 8 * i ∨ (∃ j, i + 1 ≤ j ∧ j < i + 1 + k ∧ p = 8 * j) ↔ _
    constructor
    · rintro (h | ⟨j, h1, h2, h3⟩)
      · exact ⟨i, le_rfl, by omega, h⟩
      · exact ⟨j, by omega, by omega, h3⟩
    · rintro ⟨j, h1, h2, h3⟩
      by_cases h : j = i
      · exact .inl (by rw [h3, h])
      · exact .inr ⟨j, by omega, by omega, h3⟩

theorem portsFrom_nodup {k : ℕ} : ∀ {i : ℕ}, (portsFrom k i).Nodup := by
  induction k with
  | zero => intro i; simp [portsFrom]
  | succ k ih =>
    intro i
    refine List.nodup_cons.2 ⟨fun h => ?_, ih⟩
    obtain ⟨j, h1, -, h3⟩ := mem_portsFrom.1 h
    change i + 1 ≤ j at h1
    change 8 * i = 8 * j at h3
    omega

theorem portsFrom_length {k : ℕ} : ∀ {i : ℕ}, (portsFrom k i).length = k := by
  induction k with
  | zero => intro i; rfl
  | succ k ih => intro i; simp [portsFrom, ih]

theorem mem_ports {n p : ℕ} : p ∈ portsFrom (2 * n) 0 ↔ ∃ s : Start ℕ, s.1 < n ∧ p = portOf s := by
  rw [mem_portsFrom]
  constructor
  · rintro ⟨j, -, h2, rfl⟩
    refine ⟨(j / 2, decide (j % 2 = 1)), by simp only; omega, ?_⟩
    by_cases h : j % 2 = 1 <;> simp [portOf, startNum, h] <;> omega
  · rintro ⟨s, h1, rfl⟩
    refine ⟨startNum s, by omega, ?_, rfl⟩
    obtain ⟨v, _ | _⟩ := s <;> simp [startNum] at h1 ⊢ <;> omega

theorem isPort_of_mem {n p : ℕ} (hn : n ≤ 16) (h : p ∈ portsFrom (2 * n) 0) : IsPort p := by
  obtain ⟨j, -, h2, rfl⟩ := mem_portsFrom.1 h
  exact ⟨Dvd.intro _ rfl, by omega⟩

/-- `A` encodes the terminal matching of `σ` on the vertices `0, …, n - 1`. -/
def Encodes (n A : ℕ) (σ : Start ℕ → List ℕ) : Prop :=
  GoodOn (get A) (portsFrom (2 * n) 0) ∧ ∀ s : Start ℕ, s.1 < n →
    (σ (startOf (get A (portOf s)))).getLast? = (σ s).getLast?

/-- **Soundness of the test for (relaxed) systems.** -/
theorem sysB_sound {n c A W : ℕ} {free : List ℕ} (h : sysB n c free (A, W) = true) :
    IsRelaxedSystem (natGraph n c) {s | startNum s ∈ free} (sysOf n W) ∧
      Encodes n A (sysOf n W) := by
  unfold sysB at h
  rw [cond_false_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨w1, w2, w3⟩ := wordsB_sound h1
  have key : ∀ p ∈ portsFrom (2 * n) 0, get A p ∈ portsFrom (2 * n) 0 ∧ get A (get A p) = p ∧
      get A p ≠ p ∧ ((words (Nat.mul 32 n) W).map lastMask).getD (get A p >>> 3) 0 =
        ((words (Nat.mul 32 n) W).map lastMask).getD (p >>> 3) 0 := by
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
  refine ⟨w1, fun p hp => ⟨(key p hp).1, (key p hp).2.1, (key p hp).2.2.1⟩, fun s hs => ?_⟩
  obtain ⟨k1, -, -, k4⟩ := key (portOf s) (mem_ports.2 ⟨s, hs, rfl⟩)
  obtain ⟨t, ht, hpt⟩ := mem_ports.1 k1
  have shift : ∀ s : Start ℕ, portOf s >>> 3 = startNum s := fun s => by
    rw [Nat.shiftRight_eq_div_pow, portOf]; omega
  have look : ∀ s : Start ℕ, s.1 < n →
      ∃ v, (sysOf n W s).getLast? = some v ∧
        ((words (Nat.mul 32 n) W).map lastMask).getD (startNum s) 0 = Nat.shiftLeft 1 v := by
    intro s hs
    obtain ⟨v, hv⟩ := w3 s (OGraph.mem_starts.2 (Finset.mem_range.2 hs))
    refine ⟨v, hv, ?_⟩
    rw [← lastMask_eq hv]
    exact List.getD_map (f := lastMask) (d := []) (l := words (Nat.mul 32 n) W)
      (n := startNum s)
  rw [hpt, startOf_portOf]
  rw [hpt, shift, shift] at k4
  obtain ⟨v, v1, v2⟩ := look s hs
  obtain ⟨w, x1, x2⟩ := look t ht
  rw [v2, x2] at k4
  rw [v1, x1, shiftLeft_one_inj k4]

/-- An exterior matching of `natGraph n c` as a map of ports. -/
def matchFun {n c : ℕ} (M : PerfMatching (natGraph n c).Port) (p : ℕ) : ℕ :=
  if h : (startOf p).1 ∈ (natGraph n c).verts then portOf (M.mate ⟨startOf p, h⟩).1 else 0

theorem matchFun_portOf {n c : ℕ} (M : PerfMatching (natGraph n c).Port)
    (s : (natGraph n c).Port) : matchFun M (portOf s.1) = portOf (M.mate s).1 := by
  have h : (startOf (portOf s.1)).1 ∈ (natGraph n c).verts := by
    rw [startOf_portOf]; exact s.2
  unfold matchFun
  rw [dite_eq_left h]
  congr 3
  exact Subtype.ext (startOf_portOf _)

theorem goodOn_matchFun {n c : ℕ} (M : PerfMatching (natGraph n c).Port) :
    GoodOn (matchFun M) (portsFrom (2 * n) 0) := by
  intro p hp
  obtain ⟨s, hs, rfl⟩ := mem_ports.1 hp
  have e := matchFun_portOf M ⟨s, Finset.mem_range.2 hs⟩
  have e' := matchFun_portOf M (M.mate ⟨s, Finset.mem_range.2 hs⟩)
  rw [M.mate_mate] at e'
  dsimp only at e e'
  rw [e]
  refine ⟨mem_ports.2 ⟨_, Finset.mem_range.1 (M.mate _).2, rfl⟩, e', fun h => ?_⟩
  exact M.mate_ne _ (Subtype.ext (portOf_injective h))

/-- From closed matchings of numbers to `SysCloses`. -/
theorem sysCloses_of_closesOn {n c A : ℕ} {σ : Start ℕ → List ℕ} (hA : Encodes n A σ)
    (M : PerfMatching (natGraph n c).Port)
    (h : ClosesOn (get A) (matchFun M) (portsFrom (2 * n) 0)) : SysCloses (natGraph n c) σ M := by
  intro x y
  have hx := mem_ports.2 ⟨x.1, Finset.mem_range.1 x.2, rfl⟩
  have hy := mem_ports.2 ⟨y.1, Finset.mem_range.1 y.2, rfl⟩
  have := (h _ hx _ hy).induct (P := fun p => ∃ z : (natGraph n c).Port, p = portOf z.1 ∧
    Relation.ReflTransGen (fun a b : (natGraph n c).Port =>
      (σ a.1).getLast? = (σ b.1).getLast? ∨ b = M.mate a) x z) ⟨x, rfl, .refl⟩ ?_ ?_
  · obtain ⟨z, hz, hr⟩ := this
    rwa [Subtype.ext (portOf_injective hz)]
  · rintro _ ⟨z, rfl, hr⟩
    have hz := Finset.mem_range.1 z.2
    obtain ⟨t, ht, e⟩ := mem_ports.1 (hA.1 _ (mem_ports.2 ⟨z.1, hz, rfl⟩)).1
    refine ⟨⟨t, Finset.mem_range.2 ht⟩, e, hr.tail (.inl ?_)⟩
    have := hA.2 z.1 hz
    rw [e, startOf_portOf] at this
    exact this.symm
  · rintro _ ⟨z, rfl, hr⟩
    exact ⟨M.mate z, matchFun_portOf M z, hr.tail (.inr rfl)⟩

end Eppdc.Compute
