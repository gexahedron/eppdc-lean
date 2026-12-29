module

public import Eppdc.Systems
public import Eppdc.Joining
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-!
# Words, inventories and their codes (Section `s:shortclique`)

Words are lists of natural numbers.  An entry `((i, ε), w)` is the word `w` at the start `i⁺`
(`ε = true`) or `i⁻` (`ε = false`).

The inventory of a family, the numbers of words that end at the vertices, and the starts are
recorded together in one natural number with digits to the base `1024`: the digit `12 i + j` is
the coefficient of the pair `⟨i, j⟩` with `i < j`, the digit `144 + v` is the number of words that
end at `v`, and the digit `156 + 2 i + ε` is the number of words at the start `(i, ε)`.  So the
code of a union of families is the sum of their codes, and equality of codes is equality of
inventories, of numbers of terminal vertices, and of sets of starts.

* `system_of_code`: a family of words with the code `target m adj` is a system.  This is the first
  assertion of Lemma `A2:blocks`.
-/

@[expose] public section

namespace Eppdc.Short

open SimpleGraph

/-- A word together with its start. -/
abbrev Entry : Type := (ℕ × Bool) × List ℕ

/-- The code of the pair `⟨a, b⟩`. -/
def pairCode (a b : ℕ) : ℕ := if a < b then 12 * a + b else 12 * b + a

/-- The codes of the pairs of consecutive letters of a word: its inventory. -/
def pairs : List ℕ → List ℕ
  | a :: b :: l => pairCode a b :: pairs (b :: l)
  | _ => []

/-- The last letter of a word. -/
def last (w : List ℕ) : ℕ := w.getLastD 0

/-- The positions of the digits to which an entry contributes. -/
def exps (x : Entry) : List ℕ :=
  (156 + (2 * x.1.1 + x.1.2.toNat)) :: (144 + last x.2) :: pairs x.2

/-- The code of an entry. -/
def code (x : Entry) : ℕ := ((exps x).map fun e => 1024 ^ e).sum

/-- The code of a family of words. -/
def codeL (L : List Entry) : ℕ := (L.map code).sum

/-- The digits of the code of a system on the graph given by `adj` on `{0, …, m}`. -/
def digit (m : ℕ) (adj : ℕ → ℕ → Bool) (k : ℕ) : ℕ :=
  if k < 144 then (if k / 12 < k % 12 ∧ k % 12 ≤ m ∧ adj (k / 12) (k % 12) = true then 2 else 0)
  else if k < 156 then (if k - 144 ≤ m then 2 else 0)
  else (if (k - 156) / 2 ≤ m then 1 else 0)

/-- The code of a system on the graph given by `adj` on `{0, …, m}`: twice the sum of the edges,
two words ending at every vertex, and every start once. -/
def target (m : ℕ) (adj : ℕ → ℕ → Bool) : ℕ :=
  ((List.range 180).map fun k => digit m adj k * 1024 ^ k).sum

/-- No letter is repeated. -/
def nodupB : List ℕ → Bool
  | [] => true
  | a :: l => !(l.elem a) && nodupB l

/-- The word begins at the origin of its start, its other letters lie on the side given by the
sign, and no letter is repeated. -/
def okEntry (m : ℕ) (x : Entry) : Bool :=
  match x.2 with
  | [] => false
  | a :: l => a == x.1.1 && Nat.ble a m &&
      l.all (fun c => Nat.ble c m && (if x.1.2 then Nat.blt x.1.1 c else Nat.blt c x.1.1)) &&
      nodupB (a :: l) && Nat.ble l.length 11

theorem nodupB_iff : ∀ l, nodupB l = true ↔ l.Nodup
  | [] => by simp [nodupB]
  | a :: l => by simp [nodupB, nodupB_iff l]

/-! ### Digits -/

theorem digits_unique {B : ℕ} (hB : 0 < B) : ∀ (K : ℕ) (c d : ℕ → ℕ), (∀ k < K, c k < B) →
    (∀ k < K, d k < B) → ∑ k ∈ Finset.range K, c k * B ^ k = ∑ k ∈ Finset.range K, d k * B ^ k →
    ∀ k < K, c k = d k := by
  intro K
  induction K with
  | zero => intro c d _ _ _ k hk; omega
  | succ K ih =>
    intro c d hc hd h
    have key : ∀ c : ℕ → ℕ, ∑ k ∈ Finset.range (K + 1), c k * B ^ k =
        c 0 + B * ∑ k ∈ Finset.range K, c (k + 1) * B ^ k := by
      intro c
      rw [Finset.sum_range_succ', Finset.mul_sum, add_comm]
      congr 1
      · simp
      · exact Finset.sum_congr rfl fun k _ => by rw [pow_succ]; ring
    rw [key, key] at h
    have h0 : c 0 = d 0 := by
      have := congrArg (· % B) h
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hc 0 (by omega)),
        Nat.mod_eq_of_lt (hd 0 (by omega))] using this
    have h1 : ∑ k ∈ Finset.range K, c (k + 1) * B ^ k =
        ∑ k ∈ Finset.range K, d (k + 1) * B ^ k := by
      rw [h0] at h
      exact Nat.eq_of_mul_eq_mul_left hB (Nat.add_left_cancel h)
    intro k hk
    cases k with
    | zero => exact h0
    | succ k =>
      refine ih (fun k => c (k + 1)) (fun k => d (k + 1)) (fun k hk => ?_) (fun k hk => ?_) h1 k
        (by omega)
      · exact hc _ (by omega)
      · exact hd _ (by omega)

theorem sum_pow_eq (B K : ℕ) : ∀ l : List ℕ, (∀ e ∈ l, e < K) →
    (l.map fun e => B ^ e).sum = ∑ k ∈ Finset.range K, l.count k * B ^ k := by
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    intro h
    rw [List.map_cons, List.sum_cons, ih fun e he => h e (List.mem_cons_of_mem _ he)]
    have ha : a ∈ Finset.range K := Finset.mem_range.2 (h a List.mem_cons_self)
    simp only [List.count_cons, add_mul, Finset.sum_add_distrib]
    rw [add_comm]
    congr 1
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb
      have : (a == b) = false := by simpa using fun e : a = b => hb e.symm
      simp [this]
    · exact fun h => absurd ha h

/-! ### Pairs of a word -/

theorem pairCode_comm (a b : ℕ) : pairCode a b = pairCode b a := by
  unfold pairCode
  split_ifs <;> omega

theorem pairCode_inj {a b c d : ℕ} (ha : a < 12) (hb : b < 12) (hc : c < 12) (hd : d < 12)
    (h : pairCode a b = pairCode c d) : (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  unfold pairCode at h
  split_ifs at h <;> omega

theorem pairCode_lt {a b : ℕ} (ha : a < 12) (hb : b < 12) : pairCode a b < 144 := by
  unfold pairCode
  split_ifs <;> omega

theorem mem_pairs {k : ℕ} : ∀ {w : List ℕ}, k ∈ pairs w → ∃ a ∈ w, ∃ b ∈ w, k = pairCode a b
  | [], h => by simp [pairs] at h
  | [_], h => by simp [pairs] at h
  | a :: b :: l, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨a, by simp, b, by simp, rfl⟩
    · obtain ⟨c, hc, d, hd, e⟩ := mem_pairs h
      exact ⟨c, List.mem_cons_of_mem _ hc, d, List.mem_cons_of_mem _ hd, e⟩

theorem nodup_pairs : ∀ {w : List ℕ}, (∀ a ∈ w, a < 12) → w.Nodup → (pairs w).Nodup
  | [], _, _ => by simp [pairs]
  | [_], _, _ => by simp [pairs]
  | a :: b :: l, h, hn => by
    rw [pairs, List.nodup_cons]
    refine ⟨fun hm => ?_, nodup_pairs (fun c hc => h c (List.mem_cons_of_mem _ hc))
      (List.nodup_cons.1 hn).2⟩
    obtain ⟨c, hc, d, hd, e⟩ := mem_pairs hm
    have ha := (List.nodup_cons.1 hn).1
    rcases pairCode_inj (h a (by simp)) (h b (by simp)) (h c (List.mem_cons_of_mem _ hc))
      (h d (List.mem_cons_of_mem _ hd)) e with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact ha hc
    · exact ha hd

theorem length_pairs_le : ∀ w : List ℕ, (pairs w).length ≤ w.length
  | [] => by simp [pairs]
  | [_] => by simp [pairs]
  | a :: b :: l => by
    have := length_pairs_le (b :: l)
    simp only [pairs, List.length_cons] at this ⊢
    omega

/-- The letters as vertices. -/
def toFin (m : ℕ) (w : List ℕ) : List (Fin (m + 1)) := w.map (Fin.ofNat (m + 1))

theorem val_ofNat {m a : ℕ} (h : a ≤ m) : ((Fin.ofNat (m + 1) a : Fin (m + 1)) : ℕ) = a := by
  simp [Fin.ofNat, Nat.mod_eq_of_lt (Nat.lt_succ_of_le h)]

theorem usesEdge_toFin {m : ℕ} (hm : m ≤ 11) {u v : Fin (m + 1)} :
    ∀ {w : List ℕ}, (∀ a ∈ w, a ≤ m) →
      (UsesEdge (toFin m w) u v ↔ pairCode u v ∈ pairs w)
  | [], _ => by simp [UsesEdge, pairs, toFin]
  | [_], _ => by simp [UsesEdge, pairs, toFin]
  | a :: b :: l, h => by
    have ih := usesEdge_toFin hm (u := u) (v := v) (w := b :: l)
      fun c hc => h c (List.mem_cons_of_mem _ hc)
    have ha := h a (by simp)
    have hb := h b (by simp)
    have hu := u.2
    have hv := v.2
    have e : ∀ (x : Fin (m + 1)) (c : ℕ), c ≤ m → (x = Fin.ofNat (m + 1) c ↔ (x : ℕ) = c) :=
      fun x c hc => by rw [Fin.ext_iff, val_ofNat hc]
    simp only [toFin, List.map_cons, pairs, List.mem_cons] at ih ⊢
    rw [← ih]
    simp only [UsesEdge, List.tail_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq,
      e _ _ ha, e _ _ hb]
    have key : pairCode u v = pairCode a b ↔ ((u : ℕ) = a ∧ (v : ℕ) = b) ∨
        ((v : ℕ) = a ∧ (u : ℕ) = b) := by
      constructor
      · intro h
        rcases pairCode_inj (by omega) (by omega) (by omega) (by omega) h with h | h
        · exact Or.inl h
        · exact Or.inr ⟨h.2, h.1⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · rw [h1, h2]
        · rw [h1, h2, pairCode_comm]
    rw [key]
    tauto

/-! ### The graph and the family of arms -/

/-- The graph on `{0, …, m}` in which `i < j` are adjacent if `adj i j`. -/
def natGraph (m : ℕ) (adj : ℕ → ℕ → Bool) : SimpleGraph (Fin (m + 1)) where
  Adj u v := (u < v ∧ adj u v = true) ∨ (v < u ∧ adj v u = true)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by simp at h⟩

/-- The graph `natGraph m adj` with its natural order. -/
def natOrder (m : ℕ) (adj : ℕ → ℕ → Bool) : OGraph (Fin (m + 1)) :=
  OGraph.ofGraph (natGraph m adj) (fun i => ((i : ℕ) : ℤ))
    fun _ _ h => Fin.ext (Int.ofNat.inj h)

/-- The word at the start `s` in a family. -/
def look (L : List Entry) (s : ℕ × Bool) : List ℕ :=
  ((L.find? fun x => decide (x.1 = s)).map Prod.snd).getD []

/-- The family of paths given by a list of entries. -/
def fam (m : ℕ) (L : List Entry) (s : Start (Fin (m + 1))) : List (Fin (m + 1)) :=
  toFin m (look L (s.1, s.2))

/-- The last letter of the word at the start `s`. -/
def tlab (m : ℕ) (L : List Entry) (s : Start (Fin (m + 1))) : ℕ := last (look L (s.1, s.2))

/-- The words of `L` are arms at pairwise different starts, every start of `{0, …, m}` occurs, the
sum of the inventories is twice the sum of the edges, and two words end at every vertex. -/
structure IsFam (m : ℕ) (adj : ℕ → ℕ → Bool) (L : List Entry) : Prop where
  le : m ≤ 11
  ok : ∀ x ∈ L, okEntry m x = true
  len : L.length ≤ 24
  code : codeL L = target m adj

variable {m : ℕ} {adj : ℕ → ℕ → Bool} {L : List Entry}

theorem okEntry_spec {x : Entry} (h : okEntry m x = true) :
    x.2.head? = some x.1.1 ∧ x.2.Nodup ∧ x.2.length ≤ 12 ∧ (∀ a ∈ x.2, a ≤ m) ∧
      ∀ a ∈ x.2.tail, if x.1.2 then x.1.1 < a else a < x.1.1 := by
  obtain ⟨⟨i, ε⟩, w⟩ := x
  cases w with
  | nil => simp [okEntry] at h
  | cons a l =>
    simp only [okEntry, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, nodupB_iff,
      Nat.ble_eq] at h
    obtain ⟨⟨⟨⟨rfl, ha⟩, hl⟩, hn⟩, hlen⟩ := h
    refine ⟨rfl, hn, Nat.succ_le_succ hlen, ?_, ?_⟩
    · intro b hb
      rcases List.mem_cons.1 hb with rfl | hb
      · exact ha
      · exact (hl b hb).1
    · intro b hb
      have := (hl b hb).2
      cases ε <;> simpa [Nat.blt_eq] using this

theorem last_mem {w : List ℕ} (h : w ≠ []) : last w ∈ w := by
  unfold last
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getLast_of_ne_nil h]
  exact List.getLast_mem h

theorem ne_nil_of_ok {x : Entry} (h : okEntry m x = true) : x.2 ≠ [] := by
  have := (okEntry_spec h).1
  intro e
  rw [e] at this
  simp at this

namespace IsFam

variable (H : IsFam m adj L)
include H

theorem exps_lt {x : Entry} (hx : x ∈ L) : ∀ e ∈ exps x, e < 180 := by
  obtain ⟨h1, -, -, h4, -⟩ := okEntry_spec (H.ok x hx)
  have hm := H.le
  have hs : x.1.1 ≤ m := h4 _ (List.mem_of_mem_head? h1)
  have hl : last x.2 ≤ m := h4 _ (last_mem (ne_nil_of_ok (H.ok x hx)))
  have hb : x.1.2.toNat ≤ 1 := Bool.toNat_le _
  intro e he
  rcases List.mem_cons.1 he with rfl | he
  · omega
  rcases List.mem_cons.1 he with rfl | he
  · omega
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_pairs he
  have := pairCode_lt (Nat.lt_succ_of_le ((h4 a ha).trans hm))
    (Nat.lt_succ_of_le ((h4 b hb).trans hm))
  omega

theorem count_exps {k : ℕ} (hk : k < 180) : (L.flatMap exps).count k = digit m adj k := by
  have e1 : ∀ L : List Entry, codeL L = ((L.flatMap exps).map fun e => 1024 ^ e).sum := by
    intro L
    induction L with
    | nil => rfl
    | cons x L ih =>
      rw [List.flatMap_cons, List.map_append, List.sum_append, ← ih]
      rfl
  have e2 : target m adj = ∑ k ∈ Finset.range 180, digit m adj k * 1024 ^ k := by
    have : ∀ n (f : ℕ → ℕ), ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k := by
      intro n f
      induction n with
      | zero => rfl
      | succ n ih => rw [List.range_succ, Finset.sum_range_succ]; simp [ih]
    exact this 180 _
  have h := H.code
  rw [e1, e2, sum_pow_eq 1024 180 _ (by
    intro e he
    obtain ⟨x, hx, he⟩ := List.mem_flatMap.1 he
    exact H.exps_lt hx e he)] at h
  refine digits_unique (by norm_num) 180 _ _ (fun k _ => ?_) (fun k _ => ?_) h k hk
  · refine List.count_le_length.trans_lt ?_
    have : ∀ L : List Entry, (∀ x ∈ L, okEntry m x = true) →
        (L.flatMap exps).length ≤ 14 * L.length := by
      intro L
      induction L with
      | nil => simp
      | cons x L ih =>
        intro h
        have h1 := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
        have h2 := (okEntry_spec (h x List.mem_cons_self)).2.2.1
        have h3 := length_pairs_le x.2
        simp only [List.flatMap_cons, List.length_append, exps, List.length_cons] at h1 ⊢
        omega
    have := this L H.ok
    have := H.len
    omega
  · unfold digit
    split_ifs <;> norm_num

end IsFam

end Eppdc.Short
