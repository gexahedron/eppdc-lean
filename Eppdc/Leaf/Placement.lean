module

public import Eppdc.Leaf.Arrange

/-!
# The placements of `lem:star` for lists of units

* `Covers G W v P`: the sets of the packs in the list `P` are pairwise disjoint, there are no edges
  between them, and together with `v` they form `W`.
* `IsTop p x`: `x` is the greatest vertex of the order `v, D` of `p`; when `p` is placed on the left
  of `v`, the vertex `x` becomes the smallest one.
* One theorem for every case of `lem:star` that is used: the first pack `px` on the left contains `x`.
-/

@[expose] public section

namespace Eppdc.Leaf

open Eppdc SimpleGraph Joining Branch Eppdc.Star

universe u

variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {v x : V} {W : Finset V}

/-- The sets of two packs are disjoint and not joined by an edge. -/
def Sep (p q : Pack G v) : Prop :=
  (∀ u ∈ p.D, u ∉ q.D) ∧ ∀ u ∈ p.D, ∀ w ∈ q.D, ¬ G.Adj u w

/-- Separation is symmetric. -/
theorem Sep.symm {p q : Pack G v} (h : Sep p q) : Sep q p :=
  ⟨fun u hu hu' => h.1 u hu' hu, fun u hu w hw e => h.2 w hw u hu e.symm⟩

/-- The packs of the list are separated and cover `W` together with `v`. -/
structure Covers (G : SimpleGraph V) (W : Finset V) (v : V) (P : List (Pack G v)) : Prop where
  pair : P.Pairwise Sep
  mem : ∀ u, u ∈ W ↔ u = v ∨ ∃ p ∈ P, u ∈ p.D

/-- The packs of a covering list can be permuted. -/
theorem Covers.perm {P Q : List (Pack G v)} (h : Covers G W v P) (hPQ : P.Perm Q) :
    Covers G W v Q :=
  ⟨(hPQ.pairwise_iff fun {_ _} h => Sep.symm h).1 h.pair, fun u => by
    rw [h.mem]; simp only [hPQ.mem_iff]⟩

/-- `x` is the greatest vertex of the pack. -/
def IsTop (p : Pack G v) (x : V) : Prop := x ∈ p.D ∧ ∀ d ∈ p.D, p.rk d ≤ p.rk x

/-- The packs on the left and on the right as one family. -/
def fam (Ls Rs : List (Pack G v)) : Fin Ls.length ⊕ Fin Rs.length → Pack G v :=
  Sum.elim Ls.get Rs.get

/-- The number of places of a list of units. -/
def places (P : List (Pack G v)) : ℕ := (P.map Pack.k).sum

/-- The sum of the widths over the positions of the list. -/
theorem sum_get (P : List (Pack G v)) : ∑ i, (P.get i).k = places P := by
  induction P with
  | nil => rfl
  | cons p P ih =>
    rw [places, List.map_cons, List.sum_cons]
    change _ = p.k + places P
    rw [← ih]
    exact Fin.sum_univ_succ _

/-- The properties of the arrangement constructed from two lists of packs. -/
structure Facts {E : OGraph V} {l r : ℕ} (Ls Rs : List (Pack G v))
    (A : Arrangement E v l r (Fin Ls.length ⊕ Fin Rs.length)) : Prop where
  width : ∀ X, A.width (A.unitAt X) = (fam Ls Rs (A.unitAt X)).k
  full : ∀ X, (fam Ls Rs (A.unitAt X)).Full → A.IsFull X
  left : ∀ (X : Fin l) (i : Fin Ls.length) (c : ℕ), c < (Ls.get i).k →
    (X : ℕ) = ∑ j : Fin i.val, (Ls.get (Fin.castLE i.2.le j)).k + c → A.unitAt (Sum.inl X) = Sum.inl i
  right : ∀ (X : Fin r) (i : Fin Rs.length) (c : ℕ), c < (Rs.get i).k →
    (X : ℕ) = ∑ j : Fin i.val, (Rs.get (Fin.castLE i.2.le j)).k + c → A.unitAt (Sum.inr X) = Sum.inr i

/-- An order with smallest vertex `x` is flexible if the arrangement built from the lists is. -/
theorem order_of_lists {l r : ℕ} {px : Pack G v} {Ls Rs : List (Pack G v)} (hx : IsTop px x)
    (H : Covers G W v (px :: Ls ++ Rs)) (hl : places (px :: Ls) = l) (hr : places Rs = r)
    (hstar : ∀ (E : OGraph V) (A : Arrangement E v l r (Fin (px :: Ls).length ⊕ Fin Rs.length)),
      Facts (px :: Ls) Rs A → IsFlexible E) : HasFlexibleOrderFrom G W x := by
  obtain ⟨h1, h2, h3⟩ := List.pairwise_append.1 H.pair
  have hsep : ∀ j j', j ≠ j' → Sep (fam (px :: Ls) Rs j) (fam (px :: Ls) Rs j') := by
    have key : ∀ (P : List (Pack G v)), P.Pairwise Sep → ∀ i j : Fin P.length, i ≠ j →
        Sep (P.get i) (P.get j) := by
      intro P hP i j hij
      have h1 : ∀ i j : Fin P.length, i < j → Sep (P.get i) (P.get j) := fun i j h =>
        List.pairwise_iff_getElem.1 hP i j i.2 j.2 h
      rcases lt_or_gt_of_ne hij with h2 | h2
      · exact h1 i j h2
      · exact (h1 j i h2).symm
    rintro (i | i) (j | j) hij
    · exact key _ h1 i j fun e => hij (congrArg Sum.inl e)
    · exact h3 _ (List.get_mem _ _) _ (List.get_mem _ _)
    · exact (h3 _ (List.get_mem _ _) _ (List.get_mem _ _)).symm
    · exact key _ h2 i j fun e => hij (congrArg Sum.inr e)
  obtain ⟨rk, hrk, A, k1, k2, k3, k4, k5⟩ := exists_arrangement (W := W) (l := l) (r := r)
    (fam (px :: Ls) Rs) ((sum_get _).trans hl) ((sum_get _).trans hr) (fun u => by
      rw [H.mem]
      refine or_congr Iff.rfl ⟨?_, ?_⟩
      · rintro ⟨p, hp, hu⟩
        rcases List.mem_append.1 hp with hp | hp
        · obtain ⟨i, rfl⟩ := List.get_of_mem hp; exact ⟨Sum.inl i, hu⟩
        · obtain ⟨i, rfl⟩ := List.get_of_mem hp; exact ⟨Sum.inr i, hu⟩
      · rintro ⟨i | i, hu⟩
        · exact ⟨_, List.mem_append.2 (Or.inl (List.get_mem _ i)), hu⟩
        · exact ⟨_, List.mem_append.2 (Or.inr (List.get_mem _ i)), hu⟩)
    (fun j j' u hu hu' => by
      by_contra hne
      exact (hsep j j' hne).1 u hu hu')
    (fun j j' u w hu hw huw => by
      by_contra hne
      exact (hsep j j' hne).2 u hu w hw huw)
  exact ⟨rk, hrk, k1 (Nat.succ_pos _) x hx.1 hx.2, hstar _ A ⟨k2, k3, k4, k5⟩⟩

section Cases

variable {px p q : Pack G v} {Ls Rs : List (Pack G v)}

/-- `lem:star` (i) for lists of units. -/
theorem order_equal (hx : IsTop px x) (H : Covers G W v (px :: Ls ++ Rs))
    (h : places (px :: Ls) = places Rs) : HasFlexibleOrderFrom G W x :=
  order_of_lists hx H h rfl fun _ A _ => isFlexible_star_equal A

/-- `lem:star` (ii) with at least three places on each side. -/
theorem order_large (hx : IsTop px x) (H : Covers G W v (px :: Ls ++ Rs))
    (h1 : 3 ≤ places (px :: Ls)) (h2 : 3 ≤ places Rs) : HasFlexibleOrderFrom G W x :=
  order_of_lists hx H rfl rfl fun _ A _ => isFlexible_star_large A h1 h2

/-- If the first pack on the right is single, then the first place on the right is a single unit. -/
theorem Facts.single_first {E : OGraph V} {l r : ℕ} {Ls Rs : List (Pack G v)}
    {A : Arrangement E v l (r + 1) (Fin Ls.length ⊕ Fin (q :: Rs).length)} (F : Facts Ls (q :: Rs) A)
    (hq : q.k = 1) : A.IsSingle (Sum.inr 0) := by
  have h := F.right 0 ⟨0, Nat.succ_pos _⟩ 0 (by change 0 < q.k; omega) (by simp)
  have h2 := F.width (Sum.inr 0)
  rw [h] at h2
  change A.width (A.unitAt _) = 1
  rw [h, h2]; exact hq

/-- `lem:star` (ii) with two and three places, where the first unit on the right is single. -/
theorem order_two_three (hx : IsTop px x) (H : Covers G W v (px :: Ls ++ q :: Rs))
    (h1 : places (px :: Ls) = 2) (h2 : places (q :: Rs) = 3) (hq : q.k = 1) :
    HasFlexibleOrderFrom G W x :=
  order_of_lists hx H h1 h2 fun _ A F => isFlexible_star_two_three A (F.single_first hq)

/-- `lem:star` (ii) with one and two places, where the first unit on the right is single. -/
theorem order_one_two (hx : IsTop px x) (H : Covers G W v (px :: Ls ++ q :: Rs))
    (h1 : places (px :: Ls) = 1) (h2 : places (q :: Rs) = 2) (hq : q.k = 1) :
    HasFlexibleOrderFrom G W x :=
  order_of_lists hx H h1 h2 fun _ A F => isFlexible_star_one_two A (F.single_first hq)

/-- If the first pack on the right is fully linked, then so is the unit at the first place on the
right. -/
theorem Facts.full_first {E : OGraph V} {l r : ℕ} {Ls Rs : List (Pack G v)}
    {A : Arrangement E v l (r + 1) (Fin Ls.length ⊕ Fin (q :: Rs).length)} (F : Facts Ls (q :: Rs) A)
    (hq : q.Full) : A.IsFull (Sum.inr 0) := by
  have h := F.right 0 ⟨0, Nat.succ_pos _⟩ 0
    (by change 0 < q.k; have := q.width; omega) (by simp)
  apply F.full
  rw [h]; exact hq

/-- `lem:star` (iii): one single unit on the left and a fully linked double unit on the right. -/
theorem order_one_double (hx : IsTop px x) (H : Covers G W v (px :: Ls ++ q :: Rs))
    (h1 : places (px :: Ls) = 1) (h2 : places (q :: Rs) = 2) (hq : q.Full) :
    HasFlexibleOrderFrom G W x :=
  order_of_lists hx H h1 h2 fun _ A F => isFlexible_star_one_double A (F.full_first hq)

/-- `lem:star` (iii) reversed: a double unit on the left and a fully linked single unit on the
right. -/
theorem order_double_one (hx : IsTop px x) (H : Covers G W v (px :: Ls ++ q :: Rs))
    (h1 : places (px :: Ls) = 2) (h2 : places (q :: Rs) = 1) (hq : q.Full) :
    HasFlexibleOrderFrom G W x :=
  order_of_lists hx H h1 h2 fun _ A F => isFlexible_star_one_double_reverse A (F.full_first hq)

/-- `lem:star` (iv): a double unit on the left and two double units on the right, the last one fully
linked. -/
theorem order_two_four (hx : IsTop px x) (H : Covers G W v (px :: Ls ++ [p, q]))
    (h1 : places (px :: Ls) = 2) (hp : p.k = 2) (hq : q.k = 2) (hf : q.Full) :
    HasFlexibleOrderFrom G W x :=
  order_of_lists hx H h1 (r := 4) (by simp [places, hp, hq]) fun _ A F => by
    have h2 : A.unitAt (Sum.inr 2) = Sum.inr ⟨1, by simp⟩ :=
      F.right 2 ⟨1, by simp⟩ 0 (by change 0 < q.k; omega) (by simp [hp])
    have h3 : A.unitAt (Sum.inr 3) = Sum.inr ⟨1, by simp⟩ :=
      F.right 3 ⟨1, by simp⟩ 1 (by change 1 < q.k; omega) (by simp [hp])
    exact isFlexible_star_two_four A (h2.trans h3.symm) (F.full _ (by rw [h2]; exact hf))

/-- `lem:star` (v): a single and a double unit on the left and two places on the right. -/
theorem order_three_two (hx : IsTop px x) (H : Covers G W v (px :: [p] ++ Rs))
    (h1 : px.k = 1) (hp : p.k = 2) (h2 : places Rs = 2) : HasFlexibleOrderFrom G W x :=
  order_of_lists hx H (l := 3) (by simp [places, h1, hp]) h2 fun _ A F => by
    have h2 : A.unitAt (Sum.inl 1) = Sum.inl ⟨1, by simp⟩ :=
      F.left 1 ⟨1, by simp⟩ 0 (by change 0 < p.k; omega) (by simp [h1])
    have h3 : A.unitAt (Sum.inl 2) = Sum.inl ⟨1, by simp⟩ :=
      F.left 2 ⟨1, by simp⟩ 1 (by change 1 < p.k; omega) (by simp [h1])
    exact isFlexible_star_three_two A (h2.trans h3.symm)

end Cases

end Eppdc.Leaf
