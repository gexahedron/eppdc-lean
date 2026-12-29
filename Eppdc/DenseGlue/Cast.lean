module

public import Eppdc.Double.Assembly
public import Eppdc.Large.LeafFlex

/-!
# Words on `ℤ` and words on `ℕ`

The systems of the first appendix are words on `ℤ`, and their positive starts are described by the
reflection `i ↦ m - i`; the third appendix uses words on `ℕ`.

* `toN w`: the word `w` with letters in `ℕ`; `refN m w`: the reflected word with letters in `ℕ`.
* `ec_toN`, `ec_refN`: the pair counts `ec` of the third and `pc` of the first appendix agree.
* `isHead_toN`, `isHead_refN`: transport of heads.
* `count_eq_eval`: the number of occurrences of a pair in a list as the value of a formal sum.
-/

@[expose] public section

namespace Eppdc.DenseGlue

open Finset

/-- The word with the same letters over `ℕ`. -/
def toN (w : List ℤ) : List ℕ := w.map Int.toNat

/-- The reflected word `i ↦ m - i` over `ℕ`. -/
def refN (m : ℕ) (w : List ℤ) : List ℕ := toN (w.map ((m : ℤ) - ·))

variable {m : ℕ} {w : List ℤ}

theorem pc_natCast (w : List ℕ) (u v : ℕ) :
    Large.pc (w.map fun k : ℕ => (k : ℤ)) u v = (Double.ec w u v : ℤ) := by
  induction w with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l =>
      simp only [List.map_cons, Large.pc_cons_cons, Double.ec_cons_cons] at ih ⊢
      rw [ih, Large.pr]
      push_cast
      congr 1
      exact if_congr (by omega) rfl rfl

theorem map_toN (h : ∀ a ∈ w, 0 ≤ a) : (toN w).map (fun k : ℕ => (k : ℤ)) = w := by
  rw [toN, List.map_map]
  conv_rhs => rw [← List.map_id w]
  exact List.map_congr_left fun a ha => Int.toNat_of_nonneg (h a ha)

/-- The pair counts of the two appendices agree. -/
theorem ec_toN (h : ∀ a ∈ w, 0 ≤ a) (u v : ℕ) : (Double.ec (toN w) u v : ℤ) = Large.pc w u v := by
  rw [← pc_natCast, map_toN h]

theorem ec_refN (h : ∀ a ∈ w, a ≤ m) (u v : ℕ) :
    (Double.ec (refN m w) u v : ℤ) = Large.pc w (m - u) (m - v) := by
  rw [refN, ec_toN, Large.pc_reflect]
  intro a ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
  have := h b hb
  omega

theorem mem_toN (h : ∀ a ∈ w, 0 ≤ a) {u : ℕ} : u ∈ toN w ↔ (u : ℤ) ∈ w := by
  rw [toN, List.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rwa [Int.toNat_of_nonneg (h a ha)]
  · exact fun hu => ⟨_, hu, Int.toNat_natCast u⟩

theorem nodup_toN (h : ∀ a ∈ w, 0 ≤ a) (hn : w.Nodup) : (toN w).Nodup :=
  hn.map_on fun a ha b hb e => by have := h a ha; have := h b hb; omega

theorem head?_toN {i : ℕ} (h : w.head? = some (i : ℤ)) : (toN w).head? = some i := by
  rw [toN, List.head?_map, h]; simp

theorem getLast?_toN {i : ℕ} (h : w.getLast? = some (i : ℤ)) : (toN w).getLast? = some i := by
  rw [toN, List.getLast?_map, h]; simp

theorem prefix_toN {p : List ℕ} (h : p.map (fun k : ℕ => (k : ℤ)) <+: w) : p <+: toN w := by
  have := h.map Int.toNat
  rwa [List.map_map, show (Int.toNat ∘ fun k : ℕ => (k : ℤ)) = id from
    funext fun k => Int.toNat_natCast k, List.map_id] at this

theorem nonneg_reflect (h : ∀ a ∈ w, a ≤ m) : ∀ a ∈ w.map ((m : ℤ) - ·), 0 ≤ a := by
  intro a ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
  have := h b hb
  omega

theorem mem_refN (h : ∀ a ∈ w, a ≤ m) {u : ℕ} : u ∈ refN m w ↔ (m : ℤ) - u ∈ w := by
  rw [refN, mem_toN (nonneg_reflect h), List.mem_map]
  constructor
  · rintro ⟨a, ha, e⟩
    rwa [← e, sub_sub_cancel]
  · exact fun hu => ⟨_, hu, by ring⟩

theorem nodup_refN (h : ∀ a ∈ w, a ≤ m) (hn : w.Nodup) : (refN m w).Nodup :=
  nodup_toN (nonneg_reflect h) (hn.map fun a b e => by simpa using e)

theorem head?_refN {i : ℕ} (h : w.head? = some ((m : ℤ) - i)) : (refN m w).head? = some i :=
  head?_toN (by rw [List.head?_map, h]; simp)

theorem getLast?_refN {a : ℤ} (h : w.getLast? = some a) :
    (refN m w).getLast? = some ((m : ℤ) - a).toNat := by
  rw [refN, toN, List.getLast?_map, List.getLast?_map, h]; rfl

/-! ### Heads -/

theorem letters_of_head {i : ℤ} (h0 : 0 ≤ i) (h1 : w.head? = some i)
    (h2 : ∀ u ∈ w.tail, 0 ≤ u ∧ u < i) : ∀ u ∈ w, 0 ≤ u ∧ u ≤ i := by
  intro u hu
  cases w with
  | nil => cases hu
  | cons a l =>
    obtain rfl : a = i := by simpa using h1
    rcases List.mem_cons.1 hu with rfl | hu
    · exact ⟨h0, le_rfl⟩
    · have := h2 u hu; omega

/-- A head at `i⁻` of the first appendix is a head at `i⁻` of the third appendix. -/
theorem isHead_toN {i k : ℕ} (h : Large.IsHead i k w) : Double.IsHead (i, false) k (toN w) := by
  have h0 := h.below_nonneg
  have h1 := h.above_lt
  have hl := letters_of_head (by omega) h.head h.tail_lt
  have hn : ∀ a ∈ w, 0 ≤ a := fun a ha => (hl a ha).1
  refine ⟨head?_toN h.head, getLast?_toN h.last, nodup_toN hn h.nodup, fun hu => ?_, fun hu => ?_,
    fun u hu => ?_⟩
  · rw [mem_toN hn] at hu
    exact h.below (by rwa [show ((k - 1 : ℕ) : ℤ) = k - 1 by omega] at hu)
  · rw [mem_toN hn] at hu
    exact h.above (by rwa [Nat.cast_add, Nat.cast_one] at hu)
  · rw [ite_eq_right (by simp)]
    dsimp only
    rcases hu with hu | hu | hu
    · rw [toN, ← List.map_tail] at hu
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hu
      have := h.tail_lt a ha; omega
    · omega
    · omega

/-- A head at `(m - j)⁻` of the first appendix is, after the reflection, a head at `j⁺` of the third
appendix. -/
theorem isHead_refN {j : ℕ} {k : ℤ} (hj : j ≤ m) (h : Large.IsHead (m - j) k w) :
    Double.IsHead (j, true) ((m : ℤ) - k).toNat (refN m w) := by
  have h0 := h.below_nonneg
  have h1 := h.above_lt
  have hl := letters_of_head (by omega) h.head h.tail_lt
  have hn : ∀ a ∈ w, a ≤ m := fun a ha => by have := hl a ha; omega
  refine ⟨head?_refN h.head, getLast?_refN h.last, nodup_refN hn h.nodup, fun hu => ?_,
    fun hu => ?_, fun u hu => ?_⟩
  · rw [mem_refN hn] at hu
    exact h.above (by rwa [show (m : ℤ) - ((((m : ℤ) - k).toNat - 1 : ℕ) : ℤ) = k + 1 by omega] at hu)
  · rw [mem_refN hn] at hu
    exact h.below (by rwa [show (m : ℤ) - ((((m : ℤ) - k).toNat + 1 : ℕ) : ℤ) = k - 1 by omega] at hu)
  · rw [ite_eq_left rfl]
    dsimp only
    rcases hu with hu | hu | hu
    · rw [refN, toN, ← List.map_tail, ← List.map_tail] at hu
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hu
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
      have := h.tail_lt b hb
      omega
    · omega
    · omega

/-! ### Lists of pairs -/

/-- A list of pairs as a formal sum. -/
def pairsFS (L : List (ℕ × ℕ)) : Large.FS :=
  L.map fun p => (1, Large.co (Int.ofNat p.1), Large.co (Int.ofNat p.2))

theorem count_eq_eval {u v : ℕ} (huv : u < v) (L : List (ℕ × ℕ)) (hL : ∀ p ∈ L, p.1 < p.2) :
    (L.count (u, v) : ℤ) = Large.eval 0 (pairsFS L) u v := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    have h1 := hL p (by simp)
    change _ = 1 * Large.pr (p.1 : ℤ) (p.2 : ℤ) u v + Large.eval 0 (pairsFS L) u v
    rw [List.count_cons, ← ih fun q hq => hL q (List.mem_cons_of_mem _ hq), Large.pr]
    push_cast
    rw [one_mul, add_comm]
    congr 1
    refine if_congr ?_ rfl rfl
    rw [beq_iff_eq, Prod.ext_iff]
    dsimp only
    omega

end Eppdc.DenseGlue
