module

public import Eppdc.Large.Inv

/-!
# The assembly lemma (Lemma `A1:assemble`)

All words live on `ℤ`.  Positive starts are described by their reflections: a family of right words
is given by words at negative starts, and `i ↦ m - i` is applied to all their letters.

* `IsWeakBoundary ℓ 𝓑 I`, `IsBoundary ℓ 𝓑 I`: Definition `A1:boundary`, with inventory `I`.  The weak
  form only requires that exchanges connect `{0, …, ℓ - 2, ℓ}`; this suffices for the assembly.
* `IsHead i k w`: `w` is a head at `i⁻` with centre `k`.
* `asmWord`, `asmSet`: the families of `A1:assemble`.
* `flexibleSet_asmSet`: Lemma `A1:assemble`.
-/

@[expose] public section

namespace Eppdc.Large

open Finset

/-- The indicator that a word ends at `v`. -/
def lst (w : List ℤ) (v : ℤ) : ℤ := if w.getLast? = some v then 1 else 0

/-- An exchange between `u` and `w` that leads from `β` to another member of `𝓑`. -/
def BExch (ℓ : ℤ) (𝓑 : Set (ℤ → List ℤ)) (β : ℤ → List ℤ) (u w : ℤ) : Prop :=
  u ≠ w ∧ ∃ β' ∈ 𝓑, ∃ a, (0 ≤ a ∧ a < 2 * ℓ) ∧ ∃ b, (0 ≤ b ∧ b < 2 * ℓ) ∧
    (β a).getLast? = some u ∧ (β b).getLast? = some w ∧
    (β' a).getLast? = some w ∧ (β' b).getLast? = some u ∧
    ∀ i, 0 ≤ i → i < 2 * ℓ → i ≠ a → i ≠ b → (β' i).getLast? = (β i).getLast?

/-- An `ℓ`-boundary with inventory `I` (Definition `A1:boundary`), where the exchanges are only
required to connect the vertices `0, …, ℓ - 2` and `ℓ`. -/
structure IsWeakBoundary (ℓ : ℤ) (𝓑 : Set (ℤ → List ℤ)) (I : ℤ → ℤ → ℤ) : Prop where
  nonempty : 𝓑.Nonempty
  head : ∀ β ∈ 𝓑, ∀ i, 0 ≤ i → i < 2 * ℓ → (β i).head? = some i
  tail_lt : ∀ β ∈ 𝓑, ∀ i, 0 ≤ i → i < 2 * ℓ → ∀ u ∈ (β i).tail, 0 ≤ u ∧ u < i
  nodup : ∀ β ∈ 𝓑, ∀ i, 0 ≤ i → i < 2 * ℓ → (β i).Nodup
  inv : ∀ β ∈ 𝓑, ∀ x y, 0 ≤ x → x < y → ∑ i ∈ Ico 0 (2 * ℓ), pc (β i) x y = I x y
  term : ∀ β ∈ 𝓑, ∀ v, ∑ i ∈ Ico 0 (2 * ℓ), lst (β i) v =
    if 0 ≤ v ∧ v ≤ ℓ - 2 then 2 else if v = ℓ - 1 ∨ v = ℓ then 1 else 0
  conn : ∀ β ∈ 𝓑, ∀ u w, (0 ≤ u ∧ u ≤ ℓ ∧ u ≠ ℓ - 1) → (0 ≤ w ∧ w ≤ ℓ ∧ w ≠ ℓ - 1) →
    Relation.ReflTransGen (BExch ℓ 𝓑 β) u w

/-- An `ℓ`-boundary with inventory `I` (Definition `A1:boundary`). -/
structure IsBoundary (ℓ : ℤ) (𝓑 : Set (ℤ → List ℤ)) (I : ℤ → ℤ → ℤ) : Prop
    extends IsWeakBoundary ℓ 𝓑 I where
  conn_all : ∀ β ∈ 𝓑, ∀ u w, (0 ≤ u ∧ u ≤ ℓ) → (0 ≤ w ∧ w ≤ ℓ) →
    Relation.ReflTransGen (BExch ℓ 𝓑 β) u w

/-- The word `w` is a head at `i⁻` with centre `k`. -/
structure IsHead (i k : ℤ) (w : List ℤ) : Prop where
  head : w.head? = some i
  last : w.getLast? = some k
  nodup : w.Nodup
  tail_lt : ∀ u ∈ w.tail, 0 ≤ u ∧ u < i
  below : k - 1 ∉ w
  above : k + 1 ∉ w
  below_nonneg : 0 ≤ k - 1
  above_lt : k + 1 < i

/-- The tail with centre `k` without its first letter: it ends at `k + 1` if `d` is true and at
`k - 1` otherwise, and it is short if `q` is true. -/
def tl (k : ℤ) (d q : Bool) : List ℤ :=
  if d then (if q then [k + 1] else [k - 1, k + 1]) else (if q then [k - 1] else [k + 1, k - 1])

/-- The direction of the tail at the start with index `i` and with the choice `b`. -/
def dir (i : ℤ) (b : Bool) : Bool := if i % 2 = 0 then b else !b

/-- The left words of an assembled family. -/
def leftWord (ℓ : ℤ) (β hL : ℤ → List ℤ) (Q ε : ℤ → Bool) (i : ℤ) : List ℤ :=
  if i < 2 * ℓ then β i else hL i ++ tl (i / 2) (dir i (ε (i / 2))) (Q (i / 2))

/-- The right words of an assembled family, before the reflection. -/
def rightWord (m : ℤ) (β' hR : ℤ → List ℤ) (Q ε : ℤ → Bool) (i : ℤ) : List ℤ :=
  if i < 10 then β' i else hR i ++ tl (i / 2) (dir i (ε (m - i / 2))) (Q (m - i / 2))

/-- An assembled family of words. -/
def asmWord (m ℓ : ℤ) (β β' hL hR : ℤ → List ℤ) (Q ε : ℤ → Bool) (s : Start ℤ) : List ℤ :=
  if s.2 then (rightWord m β' hR Q ε (m - s.1)).map (m - ·) else leftWord ℓ β hL Q ε s.1

/-- The set of all families of `A1:assemble`. -/
def asmSet (m ℓ : ℤ) (𝓑 𝓑' : Set (ℤ → List ℤ)) (hL hR : ℤ → List ℤ) (Q : ℤ → Bool) :
    Set (Start ℤ → List ℤ) :=
  {σ | ∃ β ∈ 𝓑, ∃ β' ∈ 𝓑', ∃ ε : ℤ → Bool, σ = asmWord m ℓ β β' hL hR Q ε}

/-- The inventory of the two tails with centre `k`. -/
def tlInv (Q : ℤ → Bool) (k x y : ℤ) : ℤ :=
  pr (k - 1) k x y + pr k (k + 1) x y + if Q k then 0 else 2 * pr (k - 1) (k + 1) x y

/-- The inventory of the families of `A1:assemble`. -/
def asmInv (m ℓ : ℤ) (I I' : ℤ → ℤ → ℤ) (hL hR : ℤ → List ℤ) (Q : ℤ → Bool) (x y : ℤ) : ℤ :=
  (I x y + ∑ i ∈ Icc (2 * ℓ) m, pc (hL i) x y) +
    (I' (m - y) (m - x) + ∑ i ∈ Icc 10 m, pc (hR i) (m - y) (m - x)) +
      ∑ k ∈ Icc ℓ (m - 5), tlInv Q k x y

variable {m ℓ i k v x y : ℤ} {d q b : Bool} {w : List ℤ}

theorem tl_getLast? : (tl k d q).getLast? = some (if d then k + 1 else k - 1) := by
  unfold tl; cases d <;> cases q <;> rfl

theorem tl_ne_nil : tl k d q ≠ [] := by
  unfold tl; cases d <;> cases q <;> simp

theorem mem_tl {u : ℤ} (h : u ∈ tl k d q) : u = k - 1 ∨ u = k + 1 := by
  unfold tl at h; cases d <;> cases q <;> simp at h <;> tauto

theorem getLast?_append_tl : (w ++ tl k d q).getLast? = some (if d then k + 1 else k - 1) := by
  rw [List.getLast?_append_of_ne_nil _ tl_ne_nil, tl_getLast?]

theorem pc_tl_add (Q : ℤ → Bool) :
    pc (k :: tl k d (Q k)) x y + pc (k :: tl k (!d) (Q k)) x y = tlInv Q k x y := by
  unfold tl tlInv
  have h1 := pr_symm (a := k) (b := k - 1) (x := x) (y := y)
  have h2 := pr_symm (a := k + 1) (b := k - 1) (x := x) (y := y)
  cases d <;> cases Q k <;> simp [h1, h2] <;> ring

theorem pc_tl_reflect (k' : ℤ) :
    pc (k' :: tl k' d q) (m - x) (m - y) = pc ((m - k') :: tl (m - k') (!d) q) x y := by
  rw [← pc_reflect]
  congr 1
  unfold tl
  cases d <;> cases q <;> simp <;> omega

/-- The heads with centre `k` are paired: a sum over all heads of a quantity that depends only on the
centre and on the direction of the tail. -/
theorem sum_centres (F : ℤ → Bool → ℤ) (ε : ℤ → Bool) (hm : 2 * ℓ ≤ m) (hℓ : 5 ≤ ℓ) :
    ∑ i ∈ Icc (2 * ℓ) m, F (i / 2) (dir i (ε (i / 2))) +
      ∑ i ∈ Icc 10 m, F (m - i / 2) (!dir i (ε (m - i / 2))) =
    ∑ k ∈ Icc ℓ (m - 5), (F k (ε k) + F k (!ε k)) := by
  have e1 := sum_Icc_parity (fun i => F (i / 2) (dir i (ε (i / 2)))) ℓ m
  have e2 := sum_Icc_parity (fun i => F (m - i / 2) (!dir i (ε (m - i / 2)))) 5 m
  have d0 : ∀ (k : ℤ) b, dir (2 * k) b = b := fun k b => by simp [dir]
  have d1 : ∀ (k : ℤ) b, dir (2 * k + 1) b = !b := fun k b => by
    unfold dir; rw [ite_eq_right (by omega)]
  have k0 : ∀ k : ℤ, 2 * k / 2 = k := fun k => by omega
  have k1 : ∀ k : ℤ, (2 * k + 1) / 2 = k := fun k => by omega
  simp only [d0, d1, k0, k1, Bool.not_not] at e1 e2
  rw [show (2 : ℤ) * 5 = 10 by norm_num] at e2
  rw [sum_Icc_reflect (fun k => F k (!ε k)), sum_Icc_reflect (fun k => F k (ε k)),
    show m - (m - 1) / 2 = m / 2 + 1 by omega, show m - m / 2 = (m - 1) / 2 + 1 by omega] at e2
  have e3 := sum_Icc_split (fun k => F k (ε k)) (a := ℓ) (b := m / 2) (c := m - 5) (by omega)
    (by omega)
  have e4 := sum_Icc_split (fun k => F k (!ε k)) (a := ℓ) (b := (m - 1) / 2) (c := m - 5)
    (by omega) (by omega)
  rw [e1, e2, sum_add_distrib, e3, e4]
  ring

section Family

variable {𝓑 𝓑' : Set (ℤ → List ℤ)} {I I' : ℤ → ℤ → ℤ} {hL hR β β' : ℤ → List ℤ} {Q ε : ℤ → Bool}
  {D : OGraph ℤ}

theorem IsHead.word (h : IsHead i k w) : (w ++ tl k d q).head? = some i ∧ (w ++ tl k d q).Nodup ∧
    ∀ u ∈ (w ++ tl k d q).tail, 0 ≤ u ∧ u < i := by
  have hw : w ≠ [] := by rintro rfl; simpa using h.head
  refine ⟨by rw [List.head?_append_of_ne_nil _ hw, h.head], ?_, ?_⟩
  · refine List.nodup_append.2 ⟨h.nodup, ?_, ?_⟩
    · unfold tl; cases d <;> cases q <;> simp <;> omega
    · rintro a ha b hb rfl
      rcases mem_tl hb with rfl | rfl
      · exact h.below ha
      · exact h.above ha
  · intro u hu
    rw [List.tail_append_of_ne_nil hw] at hu
    rcases List.mem_append.1 hu with hu | hu
    · exact h.tail_lt u hu
    · have := h.below_nonneg
      have := h.above_lt
      rcases mem_tl hu with rfl | rfl <;> constructor <;> omega

theorem leftWord_ok (hB : IsWeakBoundary ℓ 𝓑 I) (hβ : β ∈ 𝓑)
    (hH : ∀ i, 2 * ℓ ≤ i → i ≤ m → IsHead i (i / 2) (hL i)) (h0 : 0 ≤ i) (h1 : i ≤ m) :
    (leftWord ℓ β hL Q ε i).head? = some i ∧ (leftWord ℓ β hL Q ε i).Nodup ∧
      ∀ u ∈ (leftWord ℓ β hL Q ε i).tail, 0 ≤ u ∧ u < i := by
  unfold leftWord
  split_ifs with h
  · exact ⟨hB.head β hβ i h0 h, hB.nodup β hβ i h0 h, hB.tail_lt β hβ i h0 h⟩
  · exact (hH i (by omega) h1).word

theorem rightWord_ok (hB : IsWeakBoundary 5 𝓑' I') (hβ : β' ∈ 𝓑')
    (hH : ∀ i, 10 ≤ i → i ≤ m → IsHead i (i / 2) (hR i)) (h0 : 0 ≤ i) (h1 : i ≤ m) :
    (rightWord m β' hR Q ε i).head? = some i ∧ (rightWord m β' hR Q ε i).Nodup ∧
      ∀ u ∈ (rightWord m β' hR Q ε i).tail, 0 ≤ u ∧ u < i := by
  unfold rightWord
  split_ifs with h
  · exact ⟨hB.head β' hβ i h0 (by omega), hB.nodup β' hβ i h0 (by omega),
      hB.tail_lt β' hβ i h0 (by omega)⟩
  · exact (hH i (by omega) h1).word

theorem sum_starts (hD : D.verts = Icc 0 m) (F : Start ℤ → ℤ) :
    ∑ s ∈ D.starts, F s = ∑ i ∈ Icc 0 m, F (i, false) + ∑ i ∈ Icc 0 m, F (m - i, true) := by
  unfold OGraph.starts
  rw [hD, sum_product]
  simp only [Fintype.sum_bool]
  rw [sum_add_distrib, add_comm, sum_Icc_reflect (fun i => F (i, true)), sub_self, sub_zero]

/-- The inventory of an assembled family. -/
theorem sum_pc_asmWord (hD : D.verts = Icc 0 m) (hB : IsWeakBoundary ℓ 𝓑 I)
    (hB' : IsWeakBoundary 5 𝓑' I') (hβ : β ∈ 𝓑) (hβ' : β' ∈ 𝓑') (hℓ : 5 ≤ ℓ) (hm : 2 * ℓ ≤ m)
    (hHL : ∀ i, 2 * ℓ ≤ i → i ≤ m → IsHead i (i / 2) (hL i))
    (hHR : ∀ i, 10 ≤ i → i ≤ m → IsHead i (i / 2) (hR i)) (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ m) :
    ∑ s ∈ D.starts, pc (asmWord m ℓ β β' hL hR Q ε s) x y = asmInv m ℓ I I' hL hR Q x y := by
  rw [sum_starts hD]
  simp only [asmWord, Bool.false_eq_true, ite_false, ite_true, sub_sub_cancel, pc_reflect]
  rw [sum_Icc_split' _ (b := 2 * ℓ) (by omega) (by omega),
    sum_Icc_split' (fun i => pc (rightWord m β' hR Q ε i) (m - x) (m - y)) (b := 10) (by omega)
      (by omega)]
  have a1 : ∑ i ∈ Ico 0 (2 * ℓ), pc (leftWord ℓ β hL Q ε i) x y = I x y := by
    rw [← hB.inv β hβ x y hx hxy]
    refine sum_congr rfl fun i hi => ?_
    rw [leftWord, ite_eq_left (mem_Ico.1 hi).2]
  have a2 : ∑ i ∈ Ico 0 10, pc (rightWord m β' hR Q ε i) (m - x) (m - y) = I' (m - y) (m - x) := by
    rw [← hB'.inv β' hβ' (m - y) (m - x) (by omega) (by omega)]
    refine sum_congr rfl fun i hi => ?_
    rw [rightWord, ite_eq_left (lt_of_lt_of_eq (mem_Ico.1 hi).2 (by norm_num)), pc_swap]
  have a3 : ∑ i ∈ Icc (2 * ℓ) m, pc (leftWord ℓ β hL Q ε i) x y =
      ∑ i ∈ Icc (2 * ℓ) m, pc (hL i) x y +
        ∑ i ∈ Icc (2 * ℓ) m, (fun k d => pc (k :: tl k d (Q k)) x y) (i / 2) (dir i (ε (i / 2))) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    have hi := mem_Icc.1 hi
    rw [leftWord, ite_eq_right (by omega), pc_append_of_last (hHL i hi.1 hi.2).last]
  have a4 : ∑ i ∈ Icc 10 m, pc (rightWord m β' hR Q ε i) (m - x) (m - y) =
      ∑ i ∈ Icc 10 m, pc (hR i) (m - y) (m - x) +
        ∑ i ∈ Icc 10 m, (fun k d => pc (k :: tl k d (Q k)) x y) (m - i / 2)
          (!dir i (ε (m - i / 2))) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    have hi := mem_Icc.1 hi
    rw [rightWord, ite_eq_right (by omega), pc_append_of_last (hHR i hi.1 hi.2).last, pc_tl_reflect,
      pc_swap]
  have a5 := sum_centres (fun k d => pc (k :: tl k d (Q k)) x y) ε hm hℓ
  have a6 : ∑ k ∈ Icc ℓ (m - 5), ((fun k d => pc (k :: tl k d (Q k)) x y) k (ε k) +
      (fun k d => pc (k :: tl k d (Q k)) x y) k (!ε k)) = ∑ k ∈ Icc ℓ (m - 5), tlInv Q k x y :=
    sum_congr rfl fun k _ => pc_tl_add Q
  rw [a1, a2, a3, a4, asmInv]
  rw [a6] at a5
  linarith

theorem sum_single (a b c : ℤ) :
    ∑ k ∈ Icc a b, (if k = c then (1 : ℤ) else 0) = if a ≤ c ∧ c ≤ b then 1 else 0 := by
  rw [sum_ite_eq']; simp only [mem_Icc]

theorem lst_reflect (w : List ℤ) : lst (w.map (m - ·)) v = lst w (m - v) := by
  unfold lst
  rw [List.getLast?_map]
  congr 1; apply propext
  cases w.getLast? with
  | none => simp
  | some a => simp only [Option.map_some, Option.some.injEq]; omega

theorem lst_append_tl : lst (w ++ tl k d q) v = if v = (if d then k + 1 else k - 1) then 1 else 0 := by
  unfold lst; rw [getLast?_append_tl]; congr 1; simp only [Option.some.injEq]; exact propext eq_comm

/-- The number of words that end at a vertex. -/
theorem sum_lst_asmWord (hD : D.verts = Icc 0 m) (hB : IsWeakBoundary ℓ 𝓑 I)
    (hB' : IsWeakBoundary 5 𝓑' I') (hβ : β ∈ 𝓑) (hβ' : β' ∈ 𝓑') (hℓ : 5 ≤ ℓ) (hm : 2 * ℓ ≤ m)
    (hv : 0 ≤ v ∧ v ≤ m) :
    ∑ s ∈ D.starts, lst (asmWord m ℓ β β' hL hR Q ε s) v = 2 := by
  rw [sum_starts hD]
  simp only [asmWord, Bool.false_eq_true, ite_false, ite_true, sub_sub_cancel, lst_reflect]
  rw [sum_Icc_split' _ (b := 2 * ℓ) (by omega) (by omega),
    sum_Icc_split' (fun i => lst (rightWord m β' hR Q ε i) (m - v)) (b := 10) (by omega)
      (by omega)]
  have a1 : ∑ i ∈ Ico 0 (2 * ℓ), lst (leftWord ℓ β hL Q ε i) v =
      if 0 ≤ v ∧ v ≤ ℓ - 2 then 2 else if v = ℓ - 1 ∨ v = ℓ then 1 else 0 := by
    rw [← hB.term β hβ v]
    refine sum_congr rfl fun i hi => ?_
    rw [leftWord, ite_eq_left (mem_Ico.1 hi).2]
  have a2 : ∑ i ∈ Ico 0 10, lst (rightWord m β' hR Q ε i) (m - v) =
      if 0 ≤ m - v ∧ m - v ≤ 5 - 2 then 2 else if m - v = 5 - 1 ∨ m - v = 5 then 1 else 0 := by
    rw [← hB'.term β' hβ' (m - v)]
    refine sum_congr rfl fun i hi => ?_
    rw [rightWord, ite_eq_left (lt_of_lt_of_eq (mem_Ico.1 hi).2 (by norm_num))]
  have a3 : ∑ i ∈ Icc (2 * ℓ) m, lst (leftWord ℓ β hL Q ε i) v =
      ∑ i ∈ Icc (2 * ℓ) m, (fun k (d : Bool) => if v = (if d then k + 1 else k - 1) then (1 : ℤ) else 0)
        (i / 2) (dir i (ε (i / 2))) := by
    refine sum_congr rfl fun i hi => ?_
    have hi := mem_Icc.1 hi
    rw [leftWord, ite_eq_right (by omega), lst_append_tl]
  have a4 : ∑ i ∈ Icc 10 m, lst (rightWord m β' hR Q ε i) (m - v) =
      ∑ i ∈ Icc 10 m, (fun k (d : Bool) => if v = (if d then k + 1 else k - 1) then (1 : ℤ) else 0)
        (m - i / 2) (!dir i (ε (m - i / 2))) := by
    refine sum_congr rfl fun i hi => ?_
    have hi := mem_Icc.1 hi
    rw [rightWord, ite_eq_right (by omega), lst_append_tl]
    cases dir i (ε (m - i / 2)) <;> simp <;> congr 1 <;> apply propext <;> omega
  have a5 := sum_centres (fun k (d : Bool) => if v = (if d then k + 1 else k - 1) then (1 : ℤ) else 0)
    ε hm hℓ
  have a6 : ∑ k ∈ Icc ℓ (m - 5),
      ((fun k (d : Bool) => if v = (if d then k + 1 else k - 1) then (1 : ℤ) else 0) k (ε k) +
      (fun k (d : Bool) => if v = (if d then k + 1 else k - 1) then (1 : ℤ) else 0) k (!ε k)) =
      ∑ k ∈ Icc ℓ (m - 5), ((if k = v - 1 then (1 : ℤ) else 0) + if k = v + 1 then (1 : ℤ) else 0) := by
    refine sum_congr rfl fun k _ => ?_
    have h1 : (if v = k + 1 then (1 : ℤ) else 0) = if k = v - 1 then 1 else 0 := by
      congr 1; apply propext; omega
    have h2 : (if v = k - 1 then (1 : ℤ) else 0) = if k = v + 1 then 1 else 0 := by
      congr 1; apply propext; omega
    cases ε k <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false, h1, h2]
    rw [add_comm]
  rw [a1, a2, a3, a4]
  rw [a6, sum_add_distrib, sum_single, sum_single] at a5
  have a7 : ∀ a b c d e : ℤ, c + d = e → a + c + (b + d) = a + b + e := fun a b c d e h => by
    rw [← h]; ring
  rw [a7 _ _ _ _ _ a5]
  clear a1 a2 a3 a4 a5 a6 a7
  split_ifs <;> omega

theorem card_filter_eq (S : Finset (Start ℤ)) (p : Start ℤ → Prop) [DecidablePred p] :
    ((S.filter p).card : ℤ) = ∑ s ∈ S, if p s then 1 else 0 := by
  rw [card_filter]; push_cast; rfl

/-- The families of `A1:assemble` are systems. -/
theorem isSystem_asmWord (hD : D.verts = Icc 0 m) (hr : ∀ v, D.rank v = v)
    (hB : IsWeakBoundary ℓ 𝓑 I) (hB' : IsWeakBoundary 5 𝓑' I') (hβ : β ∈ 𝓑) (hβ' : β' ∈ 𝓑')
    (hℓ : 5 ≤ ℓ) (hm : 2 * ℓ ≤ m)
    (hHL : ∀ i, 2 * ℓ ≤ i → i ≤ m → IsHead i (i / 2) (hL i))
    (hHR : ∀ i, 10 ≤ i → i ≤ m → IsHead i (i / 2) (hR i))
    (hinv : ∀ x y, 0 ≤ x → x < y → y ≤ m →
      (D.graph.Adj x y → asmInv m ℓ I I' hL hR Q x y = 2) ∧
      (¬ D.graph.Adj x y → asmInv m ℓ I I' hL hR Q x y = 0)) :
    IsSystem D (asmWord m ℓ β β' hL hR Q ε) := by
  have hstart : ∀ s ∈ D.starts, 0 ≤ s.1 ∧ s.1 ≤ m := fun s hs => by
    have := OGraph.mem_starts.1 hs
    rw [hD, mem_Icc] at this; exact this
  -- the words without the edges
  have hword : ∀ s ∈ D.starts, (asmWord m ℓ β β' hL hR Q ε s).head? = some s.1 ∧
      (asmWord m ℓ β β' hL hR Q ε s).Nodup ∧ (∀ u ∈ (asmWord m ℓ β β' hL hR Q ε s).tail,
        (0 ≤ u ∧ u ≤ m) ∧ SignOK D s u) := by
    rintro ⟨i, _ | _⟩ hs
    · obtain ⟨h0, h1⟩ := hstart _ hs
      obtain ⟨a1, a2, a3⟩ := leftWord_ok (Q := Q) (ε := ε) hB hβ hHL h0 h1
      refine ⟨a1, a2, fun u hu => ?_⟩
      have := a3 u hu
      dsimp only at h1
      exact ⟨by omega, by rw [signOK_false, hr, hr]; exact this.2⟩
    · obtain ⟨h0, h1⟩ := hstart _ hs
      dsimp only at h0 h1
      obtain ⟨a1, a2, a3⟩ := rightWord_ok (i := m - i) (Q := Q) (ε := ε) hB' hβ' hHR (by omega)
        (by omega)
      refine ⟨?_, ?_, fun u hu => ?_⟩
      · change ((rightWord m β' hR Q ε (m - i)).map (m - ·)).head? = some i
        rw [List.head?_map, a1]; simp
      · exact a2.map fun a b h => by simpa using h
      · change u ∈ ((rightWord m β' hR Q ε (m - i)).map (m - ·)).tail at hu
        rw [← List.map_tail] at hu
        obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hu
        have := a3 z hz
        exact ⟨by omega, by rw [signOK_true, hr, hr]; omega⟩
  have hmem : ∀ s ∈ D.starts, ∀ u ∈ asmWord m ℓ β β' hL hR Q ε s, 0 ≤ u ∧ u ≤ m := by
    intro s hs u hu
    obtain ⟨h1, h2, h3⟩ := hword s hs
    generalize asmWord m ℓ β β' hL hR Q ε s = w at *
    cases w with
    | nil => simp at hu
    | cons a l =>
      rcases List.mem_cons.1 hu with rfl | hu
      · simp only [List.head?_cons, Option.some.injEq] at h1
        rw [h1]; exact hstart s hs
      · exact (h3 u hu).1
  have hsum : ∀ x y, 0 ≤ x → x < y → y ≤ m → ∑ s ∈ D.starts, pc (asmWord m ℓ β β' hL hR Q ε s) x y =
      asmInv m ℓ I I' hL hR Q x y := fun x y =>
    sum_pc_asmWord hD hB hB' hβ hβ' hℓ hm hHL hHR
  have hadj : ∀ s ∈ D.starts, ∀ x y, x < y → 0 < pc (asmWord m ℓ β β' hL hR Q ε s) x y →
      D.graph.Adj x y := by
    intro s hs x y hxy hpos
    have hu := ((pc_pos_iff _ _ _).1 hpos).mem
    have hx := hmem s hs x hu.1
    have hy := hmem s hs y hu.2
    by_contra hna
    have h1 := (hinv x y hx.1 hxy hy.2).2 hna
    rw [← hsum x y hx.1 hxy hy.2] at h1
    have := (sum_eq_zero_iff_of_nonneg fun s _ => pc_nonneg _ x y).1 h1 s hs
    omega
  have hedge : ∀ x y, x < y → D.graph.Adj x y →
      (D.starts.filter fun s => UsesEdge (asmWord m ℓ β β' hL hR Q ε s) x y).card = 2 := by
    intro x y hxy hA
    have hv := D.adj_mem hA
    rw [hD, mem_Icc, mem_Icc] at hv
    have h1 := (hinv x y hv.1.1 hxy hv.2.2).1 hA
    rw [← hsum x y hv.1.1 hxy hv.2.2] at h1
    have h2 := card_filter_eq D.starts fun s => UsesEdge (asmWord m ℓ β β' hL hR Q ε s) x y
    rw [sum_congr rfl fun s hs => (pc_eq_ite (hword s hs).2.1 x y).symm, h1] at h2
    exact_mod_cast h2
  refine ⟨fun s hs => ?_, fun u v huv => ?_, fun v hv => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hword s hs
    refine ⟨h1, isChain_of_pc fun x y hpos => ?_, h2, fun u hu => (h3 u hu).2⟩
    rcases lt_trichotomy x y with h | rfl | h
    · exact hadj s hs x y h hpos
    · exfalso
      have := (pc_pos_iff _ _ _).1 hpos
      exact this.rel (G := ⊤) (w := asmWord m ℓ β β' hL hR Q ε s) h2.isChain rfl
    · rw [pc_swap] at hpos
      exact (hadj s hs y x h hpos).symm
  · rcases lt_trichotomy u v with h | rfl | h
    · exact hedge u v h huv
    · exact absurd huv (D.graph.irrefl)
    · simp only [usesEdge_comm (u := u)]
      exact hedge v u h huv.symm
  · rw [hD, mem_Icc] at hv
    have h1 := sum_lst_asmWord (hL := hL) (hR := hR) (Q := Q) (ε := ε) hD hB hB' hβ hβ' hℓ hm hv
    have h2 := card_filter_eq D.starts
      fun s => (asmWord m ℓ β β' hL hR Q ε s).getLast? = some v
    unfold lst at h1
    rw [h1] at h2
    exact_mod_cast h2

end Family

end Eppdc.Large
