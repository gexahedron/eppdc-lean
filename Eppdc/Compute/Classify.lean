module

public import Eppdc.Compute.Check
public import Batteries.Data.Nat.Lemmas
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# The classification by marked bit masks

Let `R` be a list of bit masks of graphs on `0, …, n - 1` whose natural order is flexible.  The
check `classifyB n R` marks the images of all members of `R` under all permutations that fix `0`
and tests that every bit mask below `2 ^ (n (n - 1) / 2)` is marked, or `0` is isolated in its
graph, or `0` is adjacent to all other vertices, or the graph without `0` is disconnected (an edge
cut of the list `cutsOf n` is empty).  `hasFlexibleOrderFrom_of_classify` turns this into the
Rooted order theorem for `W.card = n`.
-/

@[expose] public section

namespace Eppdc.Compute

open Eppdc SimpleGraph

/-! ### Computational part -/

/-- All pairs `(u, v)` with `u < v < n`. -/
def pairs (n : ℕ) : List (ℕ × ℕ) := (List.range n).flatMap fun v => (List.range v).map fun u => (u, v)

/-- The bit mask of the pairs of a list with the property `f`. -/
def maskOf (f : ℕ → ℕ → Bool) (l : List (ℕ × ℕ)) : ℕ :=
  List.rec 0 (fun x _ ih => cond (f x.1 x.2) (Nat.lor (Nat.shiftLeft 1 (edgeIdx x.1 x.2)) ih) ih) l

/-- For every pair the number of the edge and the bit of its image under `p`. -/
def permTab (n : ℕ) (p : List ℕ) : List (ℕ × ℕ) :=
  (pairs n).map fun x => (edgeIdx x.1 x.2, Nat.shiftLeft 1 (edgeIdx (p.getD x.1 0) (p.getD x.2 0)))

/-- The image of the graph `c` under the permutation with the table `T`. -/
def imgB (c : ℕ) (T : List (ℕ × ℕ)) : ℕ :=
  List.rec 0 (fun x _ ih => cond (bit c x.1) (Nat.lor x.2 ih) ih) T

/-- The set of all images of the graph `c`. -/
def orbitB (c : ℕ) (Ts : List (List (ℕ × ℕ))) : ℕ :=
  List.rec 0 (fun T _ ih => Nat.lor (Nat.shiftLeft 1 (imgB c T)) ih) Ts

/-- The set of all images of all graphs of the list. -/
def marksB (Ts : List (List (ℕ × ℕ))) (R : List ℕ) : ℕ :=
  List.rec 0 (fun c _ ih => Nat.lor (orbitB c Ts) ih) R

/-- `p` is the list of the values of a permutation of `0, …, n - 1` that fixes `0`. -/
def permOK (n : ℕ) (p : List ℕ) : Bool :=
  cond (Nat.beq p.length n) (cond (pathB n 0 p) (Nat.beq (p.getD 0 0) 0) false) false

/-- All ways to insert `x` into a list. -/
def inserts (x : ℕ) : List ℕ → List (List ℕ)
  | [] => [[x]]
  | y :: l => (x :: y :: l) :: (inserts x l).map (List.cons y)

/-- All orders of a list. -/
def orders : List ℕ → List (List ℕ)
  | [] => [[]]
  | x :: l => (orders l).flatMap (inserts x)

/-- All permutations of `0, …, n - 1` that fix `0`, as lists of values. -/
def perms (n : ℕ) : List (List ℕ) := (orders ((List.range (Nat.sub n 1)).map Nat.succ)).map (List.cons 0)

/-- Vertex sets `s` with elements `a ∈ s` and `b ∉ s`, both different from `0`. -/
def cutsOf (n : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range (Nat.sub (Nat.shiftLeft 1 (Nat.sub n 2)) 1)).map fun i =>
    (Nat.mul 2 (Nat.add i 1), (((List.range n).find? (bit (Nat.mul 2 (Nat.add i 1)))).getD 0),
      Nat.sub n 1)

/-- The vertices `a` and `b` are in the range, different from `0` and separated by `s`. -/
def cutOK (n : ℕ) (x : ℕ × ℕ × ℕ) : Bool :=
  cond (bit x.1 x.2.1) (cond (bit x.1 x.2.2) false (cond (Nat.blt 0 x.2.1) (cond (Nat.blt 0 x.2.2)
    (cond (Nat.blt x.2.1 n) (Nat.blt x.2.2 n) false) false) false)) false

/-- The edges between `s` and the other vertices, without the edges at `0`. -/
def cutMask (n s : ℕ) : ℕ :=
  maskOf (fun u v => cond (Nat.beq u 0) false (xor (bit s u) (bit s v))) (pairs n)

/-- The edges at `0`. -/
def starMask (n : ℕ) : ℕ := maskOf (fun u _ => Nat.beq u 0) (pairs n)

/-- The graph `d` need not be marked, or it is marked. -/
def markedB (marks star : ℕ) (cuts : List ℕ) (d : ℕ) : Bool :=
  cond (Nat.beq (Nat.land d star) 0) true (cond (Nat.beq (Nat.land d star) star) true
    (cond (cuts.any fun m => Nat.beq (Nat.land d m) 0) true (bit marks d)))

/-- `P` holds for all numbers whose binary digits begin with those of `c`, followed by `k` further
digits. -/
def allCodes (P : ℕ → Bool) (k : ℕ) : ℕ → Bool :=
  Nat.rec P (fun _ ih c => cond (ih (Nat.mul 2 c)) (ih (Nat.add (Nat.mul 2 c) 1)) false) k

/-- The number of pairs. -/
def numPairs (n : ℕ) : ℕ := Nat.div (Nat.mul n (Nat.sub n 1)) 2

/-- The test for the classification. -/
def classifyB (n : ℕ) (R : List ℕ) : Bool :=
  cond ((perms n).all (permOK n)) (cond ((cutsOf n).all (cutOK n))
    (allCodes (markedB (marksB ((perms n).map (permTab n)) R) (starMask n)
      ((cutsOf n).map fun x => cutMask n x.1)) (numPairs n) 0) false) false

/-! ### Soundness -/

theorem mem_pairs {n u v : ℕ} : (u, v) ∈ pairs n ↔ u < v ∧ v < n := by
  simp only [pairs, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨v, hv, u, hu, rfl, rfl⟩
    exact ⟨hu, hv⟩
  · rintro ⟨h1, h2⟩
    exact ⟨v, h2, u, h1, rfl, rfl⟩

theorem testBit_maskOf {f : ℕ → ℕ → Bool} {l : List (ℕ × ℕ)} {u v : ℕ} (h : (u, v) ∈ l)
    (hf : f u v = true) : (maskOf f l).testBit (edgeIdx u v) = true := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    have e : maskOf f (x :: l) = cond (f x.1 x.2)
      ((Nat.shiftLeft 1 (edgeIdx x.1 x.2)) ||| (maskOf f l)) (maskOf f l) := rfl
    rw [e]
    rcases List.mem_cons.1 h with rfl | h
    · rw [hf, Bool.cond_true, Nat.testBit_or, testBit_one_shiftLeft]; simp
    · cases f x.1 x.2
      · exact ih h
      · rw [Bool.cond_true, Nat.testBit_or, ih h]; simp

theorem testBit_imgB {c j : ℕ} {T : List (ℕ × ℕ)} : (imgB c T).testBit j = true ↔
    ∃ x ∈ T, c.testBit x.1 = true ∧ x.2.testBit j = true := by
  induction T with
  | nil => simp [imgB]
  | cons x T ih =>
    have e : imgB c (x :: T) = cond (bit c x.1) (x.2 ||| imgB c T) (imgB c T) := rfl
    rw [e, bit_eq]
    simp only [List.mem_cons, exists_eq_or_imp]
    cases h : c.testBit x.1
    · simpa using ih
    · rw [Bool.cond_true, Nat.testBit_or, Bool.or_eq_true, ih]; simp

theorem testBit_orbitB {c d : ℕ} {Ts : List (List (ℕ × ℕ))}
    (h : (orbitB c Ts).testBit d = true) : ∃ T ∈ Ts, imgB c T = d := by
  induction Ts with
  | nil => simp [orbitB] at h
  | cons T Ts ih =>
    have e : orbitB c (T :: Ts) = (Nat.shiftLeft 1 (imgB c T)) ||| orbitB c Ts := rfl
    rw [e, Nat.testBit_or, Bool.or_eq_true, testBit_one_shiftLeft, decide_eq_true_eq] at h
    rcases h with h | h
    · exact ⟨T, by simp, h⟩
    · obtain ⟨T', h1, h2⟩ := ih h
      exact ⟨T', List.mem_cons_of_mem _ h1, h2⟩

theorem testBit_marksB {d : ℕ} {Ts : List (List (ℕ × ℕ))} {R : List ℕ}
    (h : (marksB Ts R).testBit d = true) : ∃ c ∈ R, ∃ T ∈ Ts, imgB c T = d := by
  induction R with
  | nil => simp [marksB] at h
  | cons c R ih =>
    have e : marksB Ts (c :: R) = orbitB c Ts ||| marksB Ts R := rfl
    rw [e, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨c, by simp, testBit_orbitB h⟩
    · obtain ⟨c', h1, h2⟩ := ih h
      exact ⟨c', List.mem_cons_of_mem _ h1, h2⟩

theorem allCodes_sound {P : ℕ → Bool} (k : ℕ) : ∀ {c : ℕ}, allCodes P k c = true →
    ∀ r < 2 ^ k, P (c * 2 ^ k + r) = true := by
  induction k with
  | zero =>
    intro c h r hr
    have : r = 0 := by omega
    subst this
    rw [Nat.pow_zero, Nat.mul_one, Nat.add_zero]
    exact h
  | succ k ih =>
    intro c h r hr
    have h' : cond (allCodes P k (2 * c)) (allCodes P k (2 * c + 1)) false = true := h
    rw [cond_false_eq_true] at h'
    rw [Nat.pow_succ] at hr
    by_cases h2 : r < 2 ^ k
    · have := ih h'.1 r h2
      rwa [show 2 * c * 2 ^ k + r = c * 2 ^ (k + 1) + r by ring] at this
    · have := ih h'.2 (r - 2 ^ k) (by omega)
      rwa [show (2 * c + 1) * 2 ^ k + (r - 2 ^ k) = c * 2 ^ (k + 1) + r by
        have : r = 2 ^ k + (r - 2 ^ k) := by omega
        generalize r - 2 ^ k = t at *
        subst this
        ring] at this

theorem edgeIdx_lt {n u v : ℕ} (hu : u < n) (hv : v < n) (huv : u ≠ v) :
    edgeIdx u v < numPairs n := by
  have key : ∀ {u v : ℕ}, u < v → v < n → edgeIdx u v < numPairs n := by
    intro u v h h'
    rw [edgeIdx_of_lt h]
    have h1 := tri_mono (show v + 1 ≤ n from h')
    rw [tri_succ] at h1
    change _ < n * (n - 1) / 2
    omega
  rcases Nat.lt_or_gt_of_ne huv with h | h
  · exact key h hv
  · rw [edgeIdx_comm]; exact key h hu

/-- Every graph on `Fin n` has a bit mask. -/
theorem exists_isMask {n : ℕ} (G : SimpleGraph (Fin n)) : ∃ d < 2 ^ numPairs n, IsMask G d := by
  classical
  let f : Fin (numPairs n) → Bool := fun i =>
    decide (∃ u v : Fin n, u ≠ v ∧ G.Adj u v ∧ edgeIdx u v = i.1)
  refine ⟨Nat.ofBits f, Nat.ofBits_lt_two_pow f, fun i j hij => ?_⟩
  have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
  rw [Nat.testBit_ofBits_lt f _ (edgeIdx_lt i.2 j.2 hne), decide_eq_true_eq]
  constructor
  · exact fun h => ⟨i, j, hij, h, rfl⟩
  · rintro ⟨u, v, huv, h, e⟩
    rcases (edgeIdx_inj (fun h => huv (Fin.ext h)) hne).1 e with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rwa [Fin.ext h1, Fin.ext h2] at h
    · rw [Fin.ext h1, Fin.ext h2] at h; exact h.symm

theorem land_ne_zero {d m j : ℕ} (h1 : d.testBit j = true) (h2 : m.testBit j = true) :
    Nat.beq (Nat.land d m) 0 = false := by
  refine natBeq_false fun h => ?_
  have : (d &&& m).testBit j = true := by rw [Nat.testBit_and, h1, h2]; rfl
  rw [show d &&& m = 0 from h, Nat.zero_testBit] at this
  exact absurd this (by simp)

theorem land_ne_right {d m j : ℕ} (h1 : d.testBit j = false) (h2 : m.testBit j = true) :
    Nat.beq (Nat.land d m) m = false := by
  refine natBeq_false fun h => ?_
  have : (d &&& m).testBit j = false := by rw [Nat.testBit_and, h1]; rfl
  rw [show d &&& m = m from h, h2] at this
  exact absurd this (by simp)

/-- An edge between a set `s` and its complement in a connected graph without the vertex `0`. -/
theorem testBit_cut {n : ℕ} [NeZero n] {G : SimpleGraph (Fin n)} {d : ℕ} (hd : IsMask G d)
    (hG : (G.induce {v | v ∈ (Finset.univ : Finset (Fin n)) ∧ v ≠ 0}).Connected)
    {x : ℕ × ℕ × ℕ} (hx : cutOK n x = true) :
    Nat.beq (Nat.land d (cutMask n x.1)) 0 = false := by
  obtain ⟨s, a, b⟩ := x
  unfold cutOK at hx
  dsimp only at hx ⊢
  rw [cond_false_eq_true, bit_eq, bit_eq] at hx
  obtain ⟨ha, hx⟩ := hx
  cases hb : s.testBit b with
  | true => rw [hb] at hx; exact absurd hx (by simp)
  | false =>
  rw [hb] at hx
  change cond _ _ false = true at hx
  simp only [cond_false_eq_true, blt_iff] at hx
  obtain ⟨a0, b0, an, bn⟩ := hx
  let A : {v : Fin n | v ∈ (Finset.univ : Finset (Fin n)) ∧ v ≠ 0} :=
    ⟨⟨a, an⟩, Finset.mem_univ _, fun h => by have := congrArg Fin.val h; simp at this; omega⟩
  let B : {v : Fin n | v ∈ (Finset.univ : Finset (Fin n)) ∧ v ≠ 0} :=
    ⟨⟨b, bn⟩, Finset.mem_univ _, fun h => by have := congrArg Fin.val h; simp at this; omega⟩
  obtain ⟨p⟩ := hG.preconnected A B
  obtain ⟨e, -, h1, h2⟩ := p.exists_boundary_dart {v | s.testBit v.1.1 = true} ha
    (by change ¬ s.testBit b = true; rw [hb]; simp)
  obtain ⟨⟨⟨u, hu, hu0⟩, ⟨v, hv, hv0⟩⟩, he⟩ := e
  have he : G.Adj u v := he
  have h1 : s.testBit u.1 = true := h1
  have h2 : s.testBit v.1 = false := by simpa using h2
  have u0 : u.1 ≠ 0 := fun h => hu0 (Fin.ext (by simpa using h))
  have v0 : v.1 ≠ 0 := fun h => hv0 (Fin.ext (by simpa using h))
  refine land_ne_zero ((hd u v he.ne).1 he) ?_
  unfold cutMask
  rcases Nat.lt_or_gt_of_ne (fun h => he.ne (Fin.ext h) : u.1 ≠ v.1) with h | h
  · refine testBit_maskOf (mem_pairs.2 ⟨h, v.2⟩) ?_
    rw [natBeq_false u0, bit_eq, bit_eq, h1, h2]; rfl
  · rw [edgeIdx_comm]
    refine testBit_maskOf (mem_pairs.2 ⟨h, u.2⟩) ?_
    rw [natBeq_false v0, bit_eq, bit_eq, h1, h2]; rfl

/-- A permutation that maps the graph `c` to the graph `G` transports a flexible natural order. -/
theorem hasFlexibleOrderFrom_of_perm {n : ℕ} [NeZero n] {G : SimpleGraph (Fin n)} {c d : ℕ}
    (hd : IsMask G d) {p : List ℕ} (hp : permOK n p = true) (h : imgB c (permTab n p) = d)
    (hflex : IsFlexible (natGraph n c)) : HasFlexibleOrderFrom G Finset.univ 0 := by
  have npos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  unfold permOK at hp
  simp only [cond_false_eq_true] at hp
  obtain ⟨p1, p2, p3⟩ := hp
  have hlen : p.length = n := Nat.eq_of_beq_eq_true p1
  have h0 : p.getD 0 0 = 0 := Nat.eq_of_beq_eq_true p3
  obtain ⟨q1, hnd⟩ := pathB_sound p2
  have hget : ∀ {i}, (hi : i < n) → p.getD i 0 = p[i]'(hlen ▸ hi) := fun hi =>
    List.getD_eq_getElem _ _ _
  have hlt : ∀ {i}, i < n → p.getD i 0 < n := fun hi => by
    rw [hget hi]; exact (q1 _ (List.getElem_mem _)).1
  have hidx : ∀ {i}, i < n → p.idxOf (p.getD i 0) = i := fun hi => by
    rw [hget hi]; exact hnd.idxOf_getElem _ _
  have hmem : ∀ i < n, i ∈ p := by
    have h1 : p.toFinset ⊆ Finset.range n := fun x hx =>
      Finset.mem_range.2 (q1 x (List.mem_toFinset.1 hx)).1
    have h2 := Finset.eq_of_subset_of_card_le h1 (by
      rw [List.toFinset_card_of_nodup hnd, hlen, Finset.card_range])
    intro i hi
    exact List.mem_toFinset.1 (h2 ▸ Finset.mem_range.2 hi)
  have hidxlt : ∀ {i}, i < n → p.idxOf i < n := fun hi =>
    hlen ▸ List.idxOf_lt_length_iff.2 (hmem _ hi)
  have hgetidx : ∀ {i}, i < n → p.getD (p.idxOf i) 0 = i := fun hi => by
    rw [hget (hidxlt hi)]; exact List.getElem_idxOf _
  have hinj : ∀ {i j}, i < n → j < n → i ≠ j → p.getD i 0 ≠ p.getD j 0 := fun hi hj hij h =>
    hij (by rw [← hidx hi, h, hidx hj])
  -- the edges
  have hedge : ∀ {u v}, u < n → v < n → u ≠ v →
      (c.testBit (edgeIdx u v) = true ↔ d.testBit (edgeIdx (p.getD u 0) (p.getD v 0)) = true) := by
    have key : ∀ {u v}, u < v → v < n → (c.testBit (edgeIdx u v) = true ↔
        d.testBit (edgeIdx (p.getD u 0) (p.getD v 0)) = true) := by
      intro u v huv hv
      have hu : u < n := huv.trans hv
      rw [← h, testBit_imgB]
      constructor
      · intro hc
        exact ⟨_, List.mem_map.2 ⟨(u, v), mem_pairs.2 ⟨huv, hv⟩, rfl⟩, hc, by
          rw [testBit_one_shiftLeft]; simp⟩
      · rintro ⟨x, hx, hc, hb⟩
        obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.1 hx
        obtain ⟨h1, h2⟩ := mem_pairs.1 hab
        have ha : a < n := h1.trans h2
        dsimp only at hc hb
        rw [testBit_one_shiftLeft, decide_eq_true_eq,
          edgeIdx_inj (hinj ha h2 h1.ne) (hinj hu hv huv.ne)] at hb
        rcases hb with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · rwa [show a = u by rw [← hidx ha, e1, hidx hu],
            show b = v by rw [← hidx h2, e2, hidx hv]] at hc
        · rwa [show a = v by rw [← hidx ha, e1, hidx hv],
            show b = u by rw [← hidx h2, e2, hidx hu], edgeIdx_comm] at hc
    intro u v hu hv huv
    rcases Nat.lt_or_gt_of_ne huv with h | h
    · exact key h hv
    · rw [edgeIdx_comm u v, edgeIdx_comm (p.getD u 0)]; exact key h hu
  have hr : Function.Injective fun i : Fin n => ((p.idxOf i.1 : ℕ) : ℤ) := fun i j hij => by
    have := Int.ofNat_inj.1 hij
    exact Fin.ext (by rw [← hgetidx i.2, this, hgetidx j.2])
  refine ⟨fun i => ((p.idxOf i.1 : ℕ) : ℤ), hr.injOn, fun v _ => ?_, ?_⟩
  · have : p.idxOf (0 : Fin n).1 = 0 := by
      have := hidx npos
      rwa [h0] at this
    change ((p.idxOf (0 : Fin n).1 : ℕ) : ℤ) ≤ ((p.idxOf v.1 : ℕ) : ℤ)
    rw [this]
    exact Int.natCast_nonneg _
  · refine OGraph.Iso.isFlexible_mp ⟨fun u => Fin.ofNat n (p.getD u 0), fun i => p.idxOf i.1,
      fun _ _ => Finset.mem_univ _, fun i _ => Finset.mem_range.2 (hidxlt i.2), fun u hu => ?_,
      fun i _ => ?_, fun u v huv => ?_, fun i j hij => ?_, fun u hu v hv => ?_⟩ hflex
    · have hu := Finset.mem_range.1 hu
      change p.idxOf (p.getD u 0 % n) = u
      rw [Nat.mod_eq_of_lt (hlt hu), hidx hu]
    · refine Fin.ext ?_
      change p.getD (p.idxOf i.1) 0 % n = i.1
      rw [hgetidx i.2, Nat.mod_eq_of_lt i.2]
    · obtain ⟨hu, hv, hne, hb⟩ := huv
      refine ⟨(hd _ _ fun e => hinj hu hv hne ?_).2 ?_, Finset.mem_univ _, Finset.mem_univ _⟩
      · have := congrArg Fin.val e
        change p.getD u 0 % n = p.getD v 0 % n at this
        rwa [Nat.mod_eq_of_lt (hlt hu), Nat.mod_eq_of_lt (hlt hv)] at this
      · change d.testBit (edgeIdx (p.getD u 0 % n) (p.getD v 0 % n)) = true
        rw [Nat.mod_eq_of_lt (hlt hu), Nat.mod_eq_of_lt (hlt hv)]
        exact (hedge hu hv hne).1 hb
    · have hij : G.Adj i j := hij.1
      have hne : p.idxOf i.1 ≠ p.idxOf j.1 := fun h => hij.ne (Fin.ext (by
        rw [← hgetidx i.2, h, hgetidx j.2]))
      refine ⟨hidxlt i.2, hidxlt j.2, hne, (hedge (hidxlt i.2) (hidxlt j.2) hne).2 ?_⟩
      rw [hgetidx i.2, hgetidx j.2]
      exact (hd i j hij.ne).1 hij
    · have hu := Finset.mem_range.1 hu
      have hv := Finset.mem_range.1 hv
      change (u : ℤ) < (v : ℤ) ↔
        ((p.idxOf (p.getD u 0 % n) : ℕ) : ℤ) < ((p.idxOf (p.getD v 0 % n) : ℕ) : ℤ)
      rw [Nat.mod_eq_of_lt (hlt hu), Nat.mod_eq_of_lt (hlt hv), hidx hu, hidx hv]

/-- **The classification**, for graphs on `Fin n` and the root `0`. -/
theorem hasFlexibleOrderFrom_zero {n : ℕ} [NeZero n] (R : List ℕ) (hR : classifyB n R = true)
    (hflex : ∀ c ∈ R, IsFlexible (natGraph n c)) (G : SimpleGraph (Fin n)) (hG : G.Connected)
    (h0 : Eligible G Finset.univ 0) : HasFlexibleOrderFrom G Finset.univ 0 := by
  unfold classifyB at hR
  simp only [cond_false_eq_true] at hR
  obtain ⟨r1, r2, r3⟩ := hR
  obtain ⟨d, hdlt, hd⟩ := exists_isMask G
  have hm := allCodes_sound _ r3 d hdlt
  rw [Nat.zero_mul, Nat.zero_add] at hm
  obtain ⟨-, hconn, y, -, hy0, hy⟩ := h0
  have hy0' : (0 : Fin n).1 < y.1 := by
    refine Nat.pos_of_ne_zero fun h => hy0 (Fin.ext ?_)
    rw [h]; rfl
  have star : ∀ v : Fin n, v ≠ 0 → (starMask n).testBit (edgeIdx (0 : Fin n).1 v) = true := by
    intro v hv
    have hv' : (0 : Fin n).1 < v.1 := by
      refine Nat.pos_of_ne_zero fun h => hv (Fin.ext ?_)
      rw [h]; rfl
    exact testBit_maskOf (mem_pairs.2 ⟨hv', v.2⟩) rfl
  have hnt : Nontrivial (Fin n) := ⟨y, 0, hy0⟩
  obtain ⟨z, hz⟩ := hG.preconnected.exists_adj_of_nontrivial 0
  have e1 : Nat.beq (Nat.land d (starMask n)) 0 = false :=
    land_ne_zero ((hd 0 z hz.ne).1 hz) (star z hz.ne')
  have e2 : Nat.beq (Nat.land d (starMask n)) (starMask n) = false := by
    refine land_ne_right (j := edgeIdx (0 : Fin n).1 y) ?_ (star y hy0)
    cases h : d.testBit (edgeIdx (0 : Fin n).1 y)
    · rfl
    · exact absurd ((hd 0 y hy0.symm).2 h) hy
  have e3 : (((cutsOf n).map fun x => cutMask n x.1).any fun m => Nat.beq (Nat.land d m) 0) =
      false := by
    rw [List.any_eq_false]
    intro m hm
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hm
    rw [testBit_cut hd hconn (List.all_eq_true.1 r2 x hx)]
    simp
  unfold markedB at hm
  rw [e1, e2, e3, bit_eq] at hm
  obtain ⟨c, hc, T, hT, hi⟩ := testBit_marksB hm
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hT
  exact hasFlexibleOrderFrom_of_perm hd (List.all_eq_true.1 r1 p hp) hi (hflex c hc)

universe u

/-- **The classification**, for the subgraph induced on a set of `n + 1` vertices: the form of
the Rooted order theorem `th:root`. -/
theorem hasFlexibleOrderFrom_of_classify {n : ℕ} (R : List ℕ) (hR : classifyB (n + 1) R = true)
    (hflex : ∀ c ∈ R, IsFlexible (natGraph (n + 1) c)) {V : Type u} [DecidableEq V]
    (G : SimpleGraph V) (W : Finset V) (x : V) (hG : (G.induce (W : Set V)).Connected)
    (hW : W.card = n + 1) (hx : Eligible G W x) : HasFlexibleOrderFrom G W x := by
  obtain ⟨f, hf, rfl⟩ := exists_embedding hW hx.1
  exact (hasFlexibleOrderFrom_comap_iff hf 0).1 (hasFlexibleOrderFrom_zero R hR hflex _
    ((connected_comap_iff hf).2 hG) ((eligible_comap_iff hf 0).2 hx))

/-- A list of certified graphs: every entry is a bit mask with a list of certificates, and
`n = k + 3`. -/
def certsOK (k : ℕ) (C : List (ℕ × List (ℕ × ℕ))) : Bool := C.all fun x => checkFlexible k x.1 x.2

theorem certsOK_nil {k : ℕ} : certsOK k [] = true := rfl

/-- The entries are checked in separate theorems, which keeps the caches of the kernel small. -/
theorem certsOK_cons {k c : ℕ} {L : List (ℕ × ℕ)} {C : List (ℕ × List (ℕ × ℕ))}
    (h : checkFlexible k c L = true) (h' : certsOK k C = true) : certsOK k ((c, L) :: C) = true := by
  unfold certsOK at h' ⊢
  rw [List.all_cons, h, h']; rfl

theorem certsOK_sound {k : ℕ} (hk : k ≤ 13) {C : List (ℕ × List (ℕ × ℕ))} (h : certsOK k C = true) :
    ∀ c ∈ C.map Prod.fst, IsFlexible (natGraph (k + 3) c) := by
  intro c hc
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc
  exact (checkFlexible_sound hk (List.all_eq_true.1 h x hx)).isFlexible

end Eppdc.Compute
