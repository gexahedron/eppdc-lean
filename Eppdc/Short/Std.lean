module

public import Eppdc.Short.Blocks
public import Mathlib.Data.List.GetD
public import Mathlib.Data.Finset.Dedup

/-!
# The graphs of `A2:near` and `A2:partial` up to isomorphism

By the proof of `A2:partial`, the graph is determined up to an isomorphism that fixes `u` by
`m = |K|`, the number `d` of neighbours of `u` and the number `e` of deleted edges.

* `stdAdj d e`: the standard form on `{0, …, m}`: `u = 0` has the neighbours `1, …, d`, and the
  deleted edges are `{1, 2}, {3, 4}, …, {2e - 1, 2e}`.
* `Good m d e`: for some numbering of the vertices, in which `0` is `u` and `m` is a vertex that is
  not a neighbour of `u` (or `d = m`), the natural order is flexible.
* `exists_std`: every graph as in `A2:partial` has the standard form, with a prescribed
  non-neighbour `z` of `u` as the last vertex.
* `Good.flexible`: the resulting flexible order with smallest vertex `u` and greatest vertex `z`.
-/

@[expose] public section

namespace Eppdc.Short

universe u

/-- The standard form of the graph with `d` neighbours of `0` and `e` deleted edges. -/
def stdAdj (d e a b : ℕ) : Bool :=
  if a == b then false
  else if a == 0 then Nat.ble b d
  else if b == 0 then Nat.ble a d
  else !((a - 1) / 2 == (b - 1) / 2 && Nat.ble a (2 * e) && Nat.ble b (2 * e))

/-- The standard form in the numbering given by `π`. -/
def adjT (π : List ℕ) (d e i j : ℕ) : Bool := stdAdj d e (π.getD i 0) (π.getD j 0)

/-- `π` is a permutation of `{0, …, m}` that fixes `0` and `m`. -/
def permB (m : ℕ) (π : List ℕ) : Bool :=
  π.length == m + 1 && nodupB π && π.all (fun a => Nat.ble a m) && π.getD 0 0 == 0 &&
    π.getD m 0 == m

/-- In a suitable numbering that fixes `0` and `m`, the natural order of the graph with the
parameters `m`, `d`, `e` is flexible. -/
def Good (m d e : ℕ) : Prop :=
  ∃ π, permB m π = true ∧ IsFlexible (natOrder m (adjT π d e))

/-- A case is proved by a list of blocks as in Lemma `A2:blocks`. -/
theorem good_of_blocks {m d e : ℕ} (π : List ℕ) (Bs : List Block)
    (h : (permB m π && fitsB m (adjT π d e) Bs && linkB m Bs) = true) : Good m d e := by
  simp only [Bool.and_eq_true] at h
  exact ⟨π, h.1.1, Fits.isFlexible h.1.2 h.2⟩

theorem stdAdj_iff {d e a b : ℕ} : stdAdj d e a b = true ↔ a ≠ b ∧
    ((a = 0 ∧ b ≤ d) ∨ (b = 0 ∧ a ≠ 0 ∧ a ≤ d) ∨
      (a ≠ 0 ∧ b ≠ 0 ∧ ¬ ((a - 1) / 2 = (b - 1) / 2 ∧ a ≤ 2 * e ∧ b ≤ 2 * e))) := by
  unfold stdAdj
  by_cases h : a = b
  · simp [h]
  by_cases ha : a = 0
  · simp [ha, show ¬ (0 = b) from fun h' => h (ha.trans h')]
  by_cases hb : b = 0
  · simp [ha, hb]
  · simp only [beq_iff_eq, h, ha, hb, ite_false, Bool.not_eq_true', ← Bool.not_eq_true,
      Bool.and_eq_true, Nat.ble_eq]
    tauto

theorem stdAdj_comm (d e a b : ℕ) : stdAdj d e a b = stdAdj d e b a := by
  rw [Bool.eq_iff_iff, stdAdj_iff, stdAdj_iff]
  omega

section

variable {V : Type u} [DecidableEq V] (G : SimpleGraph V)

/-- A set `N` in which the non-adjacent pairs are disjoint can be listed such that these pairs are
the first `e` pairs of consecutive entries. -/
theorem exists_pairList : ∀ (n : ℕ) (N : Finset V), N.card = n →
    (∀ a ∈ N, ∀ b ∈ N, ∀ c ∈ N, a ≠ b → a ≠ c → ¬ G.Adj a b → ¬ G.Adj a c → b = c) →
    ∃ (l : List V) (e : ℕ), l.Nodup ∧ (∀ a, a ∈ l ↔ a ∈ N) ∧ 2 * e ≤ l.length ∧
      (e ≠ 0 → ∃ a ∈ N, ∃ b ∈ N, a ≠ b ∧ ¬ G.Adj a b) ∧
      ∀ i j (hi : i < l.length) (hj : j < l.length), i ≠ j →
        (G.Adj l[i] l[j] ↔ ¬ (i / 2 = j / 2 ∧ i < 2 * e ∧ j < 2 * e)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro N hn hN
    by_cases h : ∃ a ∈ N, ∃ b ∈ N, a ≠ b ∧ ¬ G.Adj a b
    · obtain ⟨a, ha, b, hb, hab, hadj⟩ := h
      have hsub : ∀ x ∈ (N.erase a).erase b, x ∈ N ∧ x ≠ a ∧ x ≠ b := fun x hx => by
        simp only [Finset.mem_erase] at hx; tauto
      have hcard : ((N.erase a).erase b).card < n := by
        rw [← hn]
        exact (Finset.card_erase_le).trans_lt (Finset.card_erase_lt_of_mem ha)
      obtain ⟨l, e, h1, h2, h3, -, h5⟩ := ih _ hcard _ rfl fun x hx y hy z hz =>
        hN x (hsub x hx).1 y (hsub y hy).1 z (hsub z hz).1
      have hla : ∀ x ∈ l, G.Adj a x ∧ G.Adj b x := by
        intro x hx
        obtain ⟨k1, k2, k3⟩ := hsub x ((h2 x).1 hx)
        constructor
        · by_contra hc
          exact k3 (hN a ha b hb x k1 hab k2.symm hadj hc).symm
        · by_contra hc
          exact k2 (hN b hb a ha x k1 hab.symm k3.symm (fun h => hadj h.symm) hc).symm
      refine ⟨a :: b :: l, e + 1, ?_, ?_, ?_, fun _ => ⟨a, ha, b, hb, hab, hadj⟩, ?_⟩
      · have ha' : a ∉ l := fun h => (hsub a ((h2 a).1 h)).2.1 rfl
        have hb' : b ∉ l := fun h => (hsub b ((h2 b).1 h)).2.2 rfl
        simp [h1, ha', hb', hab]
      · intro x
        simp only [List.mem_cons, h2, Finset.mem_erase]
        by_cases hxa : x = a
        · simp [hxa, ha]
        · by_cases hxb : x = b
          · simp [hxb, hb]
          · simp [hxa, hxb]
      · simp only [List.length_cons]; omega
      · intro i j hi hj hij
        have mem : ∀ k (hk : k < l.length), l[k] ∈ l := fun k hk => List.getElem_mem hk
        simp only [List.length_cons] at hi hj
        rcases i with _ | _ | i <;> rcases j with _ | _ | j
        · exact absurd rfl hij
        · exact iff_of_false hadj (by omega)
        · simp only [List.getElem_cons_zero, List.getElem_cons_succ]
          refine iff_of_true (hla _ (mem _ _)).1 ?_
          omega
        · exact iff_of_false (fun h => hadj h.symm) (by omega)
        · exact absurd rfl hij
        · simp only [List.getElem_cons_zero, List.getElem_cons_succ]
          refine iff_of_true (hla _ (mem _ _)).2 ?_
          omega
        · simp only [List.getElem_cons_zero, List.getElem_cons_succ]
          refine iff_of_true (hla _ (mem _ _)).1.symm ?_
          omega
        · simp only [List.getElem_cons_zero, List.getElem_cons_succ]
          refine iff_of_true (hla _ (mem _ _)).2.symm ?_
          omega
        · simp only [List.getElem_cons_succ]
          rw [h5 i j (by omega) (by omega) (by omega)]
          omega
    · push Not at h
      refine ⟨N.toList, 0, N.nodup_toList, fun a => Finset.mem_toList, by omega, by simp, ?_⟩
      intro i j hi hj hij
      refine iff_of_true (h _ (Finset.mem_toList.1 (List.getElem_mem hi)) _
        (Finset.mem_toList.1 (List.getElem_mem hj)) fun e => hij ?_) (by omega)
      exact (N.nodup_toList.getElem_inj_iff).1 e

variable {G}

open Classical in
/-- Every graph as in `A2:partial` has the standard form.  The vertices are listed as `u`, the
neighbours of `u` with the ends of the deleted edges first, the other vertices, and `z`. -/
theorem exists_std {K : Finset V} {u z : V} (hu : u ∉ K) (hz : z ∈ K) (huz : ¬ G.Adj u z)
    (hmiss : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → ¬ G.Adj a b → G.Adj u a ∧ G.Adj u b)
    (hmatch : ∀ a ∈ K, ∀ b ∈ K, ∀ c ∈ K, a ≠ b → a ≠ c → ¬ G.Adj a b → ¬ G.Adj a c → b = c) :
    ∃ (e : ℕ) (l : List V), 2 * e ≤ (K.filter fun a => G.Adj u a).card ∧
      (e ≠ 0 → ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ ¬ G.Adj a b) ∧
      l.length = K.card + 1 ∧ l.Nodup ∧ (∀ a, a ∈ l ↔ a = u ∨ a ∈ K) ∧
      l[0]? = some u ∧ l[K.card]? = some z ∧
      ∀ i j (hi : i < l.length) (hj : j < l.length), i ≠ j →
        (G.Adj l[i] l[j] ↔ stdAdj (K.filter fun a => G.Adj u a).card e i j = true) := by
  set N := K.filter fun a => G.Adj u a with hNdef
  have hNmem : ∀ a, a ∈ N ↔ a ∈ K ∧ G.Adj u a := fun a => Finset.mem_filter
  obtain ⟨p, e, h1, h2, h3, h4, h5⟩ := exists_pairList G _ N rfl fun a ha b hb c hc =>
    hmatch a ((hNmem a).1 ha).1 b ((hNmem b).1 hb).1 c ((hNmem c).1 hc).1
  have hp : p.length = N.card := by
    rw [← List.toFinset_card_of_nodup h1]
    congr 1; ext a; simp [h2]
  set q := ((K \ N).erase z).toList with hq
  have hqmem : ∀ a, a ∈ q ↔ a ≠ z ∧ a ∈ K ∧ ¬ G.Adj u a := fun a => by
    rw [hq, Finset.mem_toList, Finset.mem_erase, Finset.mem_sdiff, hNmem]; tauto
  have hzN : z ∈ K \ N := by rw [Finset.mem_sdiff, hNmem]; tauto
  have hNK : N ⊆ K := Finset.filter_subset _ _
  have hlen : p.length + q.length + 1 = K.card := by
    have e1 := Finset.card_erase_add_one hzN
    have e2 := Finset.card_sdiff_add_card_eq_card hNK
    rw [hp, hq, Finset.length_toList]; omega
  set r := p ++ q ++ [z] with hr
  have hrlen : r.length = K.card := by rw [hr]; simp; omega
  have hrmem : ∀ a, a ∈ r ↔ a ∈ K := by
    intro a
    rw [hr]
    simp only [List.mem_append, List.mem_singleton, h2, hNmem, hqmem]
    constructor
    · rintro ((h | h) | rfl)
      · exact h.1
      · exact h.2.1
      · exact hz
    · intro ha
      by_cases haz : a = z
      · exact Or.inr haz
      · by_cases hau : G.Adj u a
        · exact Or.inl (Or.inl ⟨ha, hau⟩)
        · exact Or.inl (Or.inr ⟨haz, ha, hau⟩)
  have hrn : r.Nodup := by
    rw [hr, List.nodup_append, List.nodup_append]
    refine ⟨⟨h1, by rw [hq]; exact Finset.nodup_toList _, ?_⟩, List.nodup_singleton _, ?_⟩
    · rintro a ha b hb rfl
      exact ((hqmem a).1 hb).2.2 ((hNmem a).1 ((h2 a).1 ha)).2
    · rintro a ha b hb rfl
      rw [List.mem_singleton] at hb
      rcases List.mem_append.1 ha with ha | ha
      · rw [hb] at ha; exact huz ((hNmem z).1 ((h2 z).1 ha)).2
      · exact ((hqmem a).1 ha).1 hb
  have hrp : ∀ i (hi : i < p.length) (hi' : i < r.length), r[i] = p[i] := by
    intro i hi hi'
    simp only [hr]
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hi]
  -- the neighbours of `u` come first
  have hru : ∀ i (hi : i < r.length), G.Adj u r[i] ↔ i < p.length := by
    intro i hi
    constructor
    · intro h
      by_contra hc
      have : r[i] ∈ p := (h2 _).2 ((hNmem _).2 ⟨(hrmem _).1 (List.getElem_mem hi), h⟩)
      obtain ⟨j, hj, hj'⟩ := List.getElem_of_mem this
      have : r[j]'(by omega) = r[i] := (hrp j hj _).trans hj'
      have := (hrn.getElem_inj_iff).1 this
      omega
    · intro h
      rw [hrp i h]
      exact ((hNmem _).1 ((h2 _).1 (List.getElem_mem h))).2
  have hrr : ∀ i j (hi : i < r.length) (hj : j < r.length), i ≠ j →
      (G.Adj r[i] r[j] ↔ ¬ (i / 2 = j / 2 ∧ i < 2 * e ∧ j < 2 * e)) := by
    intro i j hi hj hij
    by_cases hc : i < p.length ∧ j < p.length
    · rw [hrp i hc.1, hrp j hc.2]
      exact h5 i j hc.1 hc.2 hij
    · refine iff_of_true ?_ (by omega)
      by_contra hn
      have := hmiss _ ((hrmem _).1 (List.getElem_mem hi)) _ ((hrmem _).1 (List.getElem_mem hj))
        (fun h => hij ((hrn.getElem_inj_iff).1 h)) hn
      rw [hru, hru] at this
      exact hc this
  refine ⟨e, u :: r, hp ▸ h3, fun he => ?_, by simp [hrlen], ?_, ?_, rfl, ?_, ?_⟩
  · obtain ⟨a, ha, b, hb, h⟩ := h4 he
    exact ⟨a, hNK ha, b, hNK hb, h⟩
  · rw [List.nodup_cons]
    exact ⟨fun h => hu ((hrmem u).1 h), hrn⟩
  · intro a; rw [List.mem_cons, hrmem]
  · obtain ⟨k, hk⟩ : ∃ k, K.card = k + 1 := ⟨p.length + q.length, hlen.symm⟩
    have hk' : k = (p ++ q).length := by rw [List.length_append]; omega
    rw [hk, List.getElem?_cons_succ, hr, hk', List.getElem?_append_right le_rfl]
    simp
  · intro i j hi hj hij
    simp only [List.length_cons] at hi hj
    rcases i with _ | i <;> rcases j with _ | j
    · exact absurd rfl hij
    · rw [List.getElem_cons_zero, List.getElem_cons_succ, hru, hp, stdAdj_iff]
      omega
    · rw [List.getElem_cons_zero, List.getElem_cons_succ, G.adj_comm, hru, hp, stdAdj_iff]
      omega
    · rw [List.getElem_cons_succ, List.getElem_cons_succ,
        hrr i j (by omega) (by omega) (by omega)]
      rw [stdAdj_iff]
      omega

/-- A good case gives a flexible order with smallest vertex `u` and greatest vertex `z`. -/
theorem Good.flexible {K : Finset V} {u z : V} {d e : ℕ} (h : Good K.card d e) {l : List V}
    (hl : l.length = K.card + 1) (hn : l.Nodup) (hm : ∀ a, a ∈ l ↔ a = u ∨ a ∈ K)
    (h0 : l[0]? = some u) (hz : l[K.card]? = some z)
    (hadj : ∀ i j (hi : i < l.length) (hj : j < l.length), i ≠ j →
      (G.Adj l[i] l[j] ↔ stdAdj d e i j = true)) :
    ∃ (r : V → ℤ) (hr : Set.InjOn r (insert u K : Finset V)), (∀ w ∈ insert u K, r u ≤ r w) ∧
      (∀ w ∈ insert u K, r w ≤ r z) ∧ IsFlexible (OGraph.induce G (insert u K) r hr) := by
  obtain ⟨π, hπ, hflex⟩ := h
  simp only [permB, Bool.and_eq_true, beq_iff_eq, nodupB_iff, List.all_eq_true, Nat.ble_eq] at hπ
  obtain ⟨⟨⟨⟨p1, p2⟩, p3⟩, p4⟩, p5⟩ := hπ
  set m := K.card with hmdef
  have hget : ∀ i : Fin (m + 1), π.getD i 0 < l.length := by
    intro i
    have : (i : ℕ) < π.length := by rw [p1]; exact i.2
    rw [List.getD_eq_getElem _ _ this, hl]
    exact Nat.lt_succ_of_le (p3 _ (List.getElem_mem this))
  let f : Fin (m + 1) → V := fun i => l[π.getD i 0]'(hget i)
  have hπinj : ∀ i j : Fin (m + 1), π.getD i 0 = π.getD j 0 → i = j := by
    intro i j hij
    have hi : (i : ℕ) < π.length := by rw [p1]; exact i.2
    have hj : (j : ℕ) < π.length := by rw [p1]; exact j.2
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at hij
    exact Fin.ext ((p2.getElem_inj_iff).1 hij)
  have hf : Function.Injective f := fun i j hij => hπinj i j ((hn.getElem_inj_iff).1 hij)
  have himg : insert u K = Finset.univ.image f := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro a ha
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
      rw [Finset.mem_insert, ← hm]
      exact List.getElem_mem _
    · rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
      exact Finset.card_insert_le _ _
  let r : V → ℤ := Function.extend f (fun i => ((i : ℕ) : ℤ)) fun _ => 0
  have hrf : ∀ i, r (f i) = ((i : ℕ) : ℤ) := fun i => hf.extend_apply _ _ i
  have hmem : ∀ w ∈ insert u K, ∃ i, f i = w := by
    intro w hw
    rw [himg] at hw
    obtain ⟨i, -, h⟩ := Finset.mem_image.1 hw
    exact ⟨i, h⟩
  have hr : Set.InjOn r (insert u K : Finset V) := by
    intro a ha b hb hab
    obtain ⟨i, rfl⟩ := hmem a (by exact_mod_cast ha)
    obtain ⟨j, rfl⟩ := hmem b (by exact_mod_cast hb)
    rw [hrf, hrf] at hab
    exact congrArg f (Fin.ext (by exact_mod_cast hab))
  have hfu : f 0 = u := by
    have : l[π.getD ((0 : Fin (m + 1)) : ℕ) 0]? = some u := by
      rw [show ((0 : Fin (m + 1)) : ℕ) = 0 from rfl, p4, h0]
    exact (List.getElem?_eq_some_iff.1 this).2
  have hfz : f (Fin.last m) = z := by
    have : l[π.getD ((Fin.last m : Fin (m + 1)) : ℕ) 0]? = some z := by
      rw [Fin.val_last, p5, hz]
    exact (List.getElem?_eq_some_iff.1 this).2
  refine ⟨r, hr, ?_, ?_, ?_⟩
  · intro w hw
    obtain ⟨i, rfl⟩ := hmem w hw
    rw [← hfu, hrf, hrf]; simp
  · intro w hw
    obtain ⟨i, rfl⟩ := hmem w hw
    rw [← hfz, hrf, hrf]
    exact_mod_cast Fin.le_last i
  · refine Joining.isFlexible_of_embedding (D := natOrder m (adjT π d e)) hf himg ?_ ?_ hflex
    · intro i _ j _
      have hi : f i ∈ insert u K := by rw [himg]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      have hj : f j ∈ insert u K := by rw [himg]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      have e1 : (OGraph.induce G (insert u K) r hr).graph.Adj (f i) (f j) ↔ G.Adj (f i) (f j) :=
        ⟨fun h => h.1, fun h => ⟨h, hi, hj⟩⟩
      rw [e1]
      change _ ↔ (i < j ∧ adjT π d e i j = true) ∨ (j < i ∧ adjT π d e j i = true)
      by_cases hij : i = j
      · subst hij; simp
      · have h1 := hadj _ _ (hget i) (hget j) fun h => hij (hπinj i j h)
        have h2 : adjT π d e j i = adjT π d e i j := stdAdj_comm _ _ _ _
        rw [h2]
        refine h1.trans ?_
        rcases lt_or_gt_of_ne hij with h | h
        · simp [h, h.not_gt, adjT]
        · simp [h, h.not_gt, adjT]
    · intro i _ j _
      change r (f i) < r (f j) ↔ ((i : ℕ) : ℤ) < ((j : ℕ) : ℤ)
      rw [hrf, hrf]

end

end Eppdc.Short
