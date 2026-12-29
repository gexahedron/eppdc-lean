module

public import Eppdc.Double.Cut

/-!
# Two contacts (Lemma `double:two`)

* `IsTwoContacts D E c x y`: the ordered graph `E = c, D⁺`: the edge `xy` and a new smallest vertex
  `c` with the contacts `x` and `y` are added to `D`.
* `twoWord c x y k σ`: the families `U` (`k = false`) and `U'` (`k = true`).
* `strongDouble_two`: Lemma `double:two`.
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Eppdc.Double

open Eppdc.Joining PerfMatching

universe u

variable {V : Type u} [DecidableEq V] {D E : OGraph V} {c x y : V}
  {σ : Start V → List V} {𝔖 : Set (Start V → List V)}

/-- The ordered graph `E` is `c, D⁺`: the graph `D` with the additional edge `xy` and the new
smallest vertex `c`, whose contacts are `x` and `y`. -/
structure IsTwoContacts (D E : OGraph V) (c x y : V) : Prop where
  verts : E.verts = insert c D.verts
  new : c ∉ D.verts
  lt : ∀ u ∈ D.verts, E.rank c < E.rank u
  rank : ∀ u ∈ D.verts, E.rank u = D.rank u
  adj : ∀ u w, E.graph.Adj u w ↔
    D.graph.Adj u w ∨ s(u, w) = s(x, y) ∨ s(u, w) = s(c, x) ∨ s(u, w) = s(c, y)

/-- The families `U` (`k = false`) and `U'` (`k = true`) of Lemma `double:two`. -/
def twoWord (c x y : V) (k : Bool) (σ : Start V → List V) (s : Start V) : List V :=
  if s = (c, true) then c :: σ (x, false)
  else if s = (c, false) then
    c :: x :: ((σ (y, true)).takeWhile fun u => decide (u ≠ x)).reverse
  else if s = (y, true) then y :: (σ (y, true)).dropWhile fun u => decide (u ≠ x)
  else if s = (x, false) then [x, y, c]
  else if s = (y, false) then (if k then [y] else [y, c])
  else if k = true ∧ (σ s).getLast? = some y then σ s ++ [c] else σ s

/-- The set of the families `U` and `U'` for all members of `𝔖`. -/
def twoSet (c x y : V) (𝔖 : Set (Start V → List V)) : Set (Start V → List V) :=
  {τ | ∃ σ ∈ 𝔖, ∃ k, τ = twoWord c x y k σ}

theorem ec_cons_of_head {a b : V} {w : List V} {u v : V} (h : w.head? = some b) :
    ec (a :: w) u v = (if (u = a ∧ v = b) ∨ (u = b ∧ v = a) then 1 else 0) + ec w u v := by
  have e := List.eq_cons_of_mem_head? h
  rw [e, ec_cons_cons]

theorem getLast?_cons_of_head {a b : V} {w : List V} (h : w.head? = some b) :
    (a :: w).getLast? = w.getLast? := by
  rw [List.eq_cons_of_mem_head? h, List.getLast?_cons_cons]

theorem ec_ite_concat (k : Bool) (w : List V) (y c a b : V) :
    ec (if k = true ∧ w.getLast? = some y then w ++ [c] else w) a b = ec w a b + lc w y *
      ((if k then 1 else 0) * (if (a = y ∧ b = c) ∨ (a = c ∧ b = y) then 1 else 0)) := by
  by_cases h : w.getLast? = some y
  · cases k
    · simp
    · rw [ite_eq_left ⟨rfl, h⟩, ec_concat_of_last h, lc_of_last h]
      simp
  · have h' : lc w y = 0 := ite_eq_right h
    rw [ite_eq_right fun e => h e.2, h']
    simp

theorem lc_ite_concat (k : Bool) (w : List V) {y c : V} (hcy : c ≠ y) (v : V) :
    lc (if k = true ∧ w.getLast? = some y then w ++ [c] else w) v +
      (if k = true ∧ v = y then 1 else 0) * lc w y =
      lc w v + (if k = true ∧ v = c then 1 else 0) * lc w y := by
  by_cases h : w.getLast? = some y
  · cases k
    · simp
    · rw [ite_eq_left ⟨rfl, h⟩, lc_of_last (a := c) (by simp), lc_of_last h, lc_of_last h]
      by_cases r1 : v = y
      · subst r1; simp [hcy.symm]
      · by_cases r2 : v = c
        · subst r2; simp [hcy]
        · simp [r1, r2]
  · have h' : lc w y = 0 := ite_eq_right h
    rw [ite_eq_right fun e => h e.2, h']
    simp

namespace IsTwoContacts

variable (H : IsTwoContacts D E c x y)
include H

theorem mem_of {u : V} (hu : u ∈ D.verts) : u ∈ E.verts := H.verts ▸ Finset.mem_insert_of_mem hu

theorem mem_c : c ∈ E.verts := H.verts ▸ Finset.mem_insert_self _ _

theorem ne_of {u : V} (hu : u ∈ D.verts) : u ≠ c := fun e => H.new (e ▸ hu)

theorem isChain {w : List V} (h : w.IsChain D.graph.Adj) : w.IsChain E.graph.Adj :=
  h.imp fun _ _ h => (H.adj _ _).2 (Or.inl h)

theorem isArm {w : List V} {s : Start V} (hs : s.1 ∈ D.verts) (h : IsArm D s w) :
    IsArm E s w := by
  refine ⟨h.1, H.isChain h.isChain, h.nodup, fun u hu => ?_⟩
  have h1 := h.sign u hu
  have h2 := h.mem_verts hs u (List.mem_of_mem_tail hu)
  unfold SignOK at h1 ⊢
  rwa [H.rank _ hs, H.rank _ h2]

theorem adj_xy : E.graph.Adj x y := (H.adj _ _).2 (by simp)
theorem adj_cx : E.graph.Adj c x := (H.adj _ _).2 (by simp)
theorem adj_cy : E.graph.Adj c y := (H.adj _ _).2 (by simp)

end IsTwoContacts

set_option maxHeartbeats 1600000 in
/-- **Lemma `double:two` (Two contacts).**  Let `y` be the smallest and `x ≠ y` the greatest vertex
of `D`, let `xy` be no edge of `D`, and let `𝔖` be a flexible set of systems on `D` such that in every
member the arm at `y⁺` contains `x` and the arm at `x⁻` does not end at `y`.  Then the families `U`
and `U'` form a strong double system on `c, D⁺`. -/
theorem strongDouble_two (H : IsTwoContacts D E c x y) (hx : x ∈ D.verts) (hy : y ∈ D.verts)
    (hxy : x ≠ y) (hmin : ∀ u ∈ D.verts, D.rank y ≤ D.rank u)
    (hmax : ∀ u ∈ D.verts, D.rank u ≤ D.rank x) (hnadj : ¬ D.graph.Adj x y)
    (h𝔖 : FlexibleSet D 𝔖) (h1 : ∀ σ ∈ 𝔖, x ∈ σ (y, true))
    (h2 : ∀ σ ∈ 𝔖, (σ (x, false)).getLast? ≠ some y) :
    StrongDouble E c (twoSet c x y 𝔖) := by
  classical
  have hcx : c ≠ x := (H.ne_of hx).symm
  have hcy : c ≠ y := (H.ne_of hy).symm
  have hylt : ∀ u ∈ D.verts, u ≠ y → D.rank y < D.rank u := fun u hu h =>
    lt_of_le_of_ne (hmin u hu) (rank_ne hy hu (Ne.symm h))
  have hltx : ∀ u ∈ D.verts, u ≠ x → D.rank u < D.rank x := fun u hu h =>
    lt_of_le_of_ne (hmax u hu) (rank_ne hu hx h)
  -- the words
  have wF1 : ∀ (k) (σ : Start V → List V), twoWord c x y k σ (c, true) = c :: σ (x, false) :=
    fun k σ => by simp [twoWord]
  have wF2 : ∀ (k) (σ : Start V → List V), twoWord c x y k σ (c, false) =
      c :: x :: ((σ (y, true)).takeWhile fun u => decide (u ≠ x)).reverse :=
    fun k σ => by simp [twoWord]
  have wy1 : ∀ (k) (σ : Start V → List V), twoWord c x y k σ (y, true) =
      y :: (σ (y, true)).dropWhile fun u => decide (u ≠ x) :=
    fun k σ => by simp [twoWord, hcy.symm]
  have wx0 : ∀ (k) (σ : Start V → List V), twoWord c x y k σ (x, false) = [x, y, c] :=
    fun k σ => by simp [twoWord, hcx.symm]
  have wy0 : ∀ (k) (σ : Start V → List V), twoWord c x y k σ (y, false) =
      if k then [y] else [y, c] :=
    fun k σ => by simp [twoWord, hcy.symm, hxy.symm]
  have wo : ∀ (k) (σ : Start V → List V) (s : Start V), s.1 ≠ c → s ≠ (y, true) → s ≠ (x, false) →
      s ≠ (y, false) → twoWord c x y k σ s =
        if k = true ∧ (σ s).getLast? = some y then σ s ++ [c] else σ s := by
    intro k σ s h1 h2 h3 h4
    have h5 : s ≠ (c, true) := fun e => h1 (congrArg Prod.fst e)
    have h6 : s ≠ (c, false) := fun e => h1 (congrArg Prod.fst e)
    simp [twoWord, h2, h3, h4, h5, h6]
  -- the arm at `y⁺`
  have split : ∀ σ ∈ 𝔖, ∃ P Q, σ (y, true) = (y :: P) ++ x :: Q ∧ x ∉ y :: P ∧
      ((σ (y, true)).takeWhile fun u => decide (u ≠ x)) = y :: P ∧
      ((σ (y, true)).dropWhile fun u => decide (u ≠ x)) = x :: Q := by
    intro σ hσ
    obtain ⟨P, Q, e1, e2, e3, e4⟩ := cut_at (h1 σ hσ)
    have harm := (h𝔖.1 σ hσ).arm (y, true) (OGraph.mem_starts.2 hy)
    cases P with
    | nil =>
      have h0 := harm.1
      rw [e1] at h0
      exact absurd (by simpa using h0) hxy
    | cons p P =>
      have h0 := harm.1
      rw [e1] at h0
      obtain rfl : p = y := by simpa using h0
      exact ⟨P, Q, e1, e2, e3, e4⟩
  have σy0 : ∀ σ ∈ 𝔖, σ (y, false) = [y] := fun σ hσ => by
    have harm := (h𝔖.1 σ hσ).arm (y, false) (OGraph.mem_starts.2 hy)
    refine arm_eq_singleton harm fun u hu h => ?_
    have := hmin u (D.adj_mem hu).2
    have := signOK_false.1 h
    omega
  -- a start different from `y⁻` whose arm ends at `y` is negative and different from `x⁻`
  have hneg : ∀ σ ∈ 𝔖, ∀ s : Start V, s.1 ∈ D.verts → s ≠ (y, false) →
      (σ s).getLast? = some y → s.1 ≠ y ∧ s ≠ (x, false) ∧ s.2 = false := by
    intro σ hσ s hs hsy hl
    have harm := (h𝔖.1 σ hσ).arm s (OGraph.mem_starts.2 hs)
    have h3 : s.1 ≠ y := by
      obtain ⟨t, ε⟩ := s
      rintro rfl
      cases ε
      · exact hsy rfl
      · obtain ⟨P, Q, e1, -, -, -⟩ := split σ hσ
        refine last_ne_head harm.nodup harm.1 ?_ hl
        rw [e1]; simp; omega
    refine ⟨h3, fun e => h2 σ hσ (e ▸ hl), ?_⟩
    obtain ⟨t, _ | _⟩ := s
    · rfl
    · exfalso
      have hm := List.mem_of_getLast? hl
      rw [harm.eq_cons] at hm
      have h4 : D.rank t < D.rank y :=
        signOK_true.1 (harm.sign y ((List.mem_cons.1 hm).resolve_left (Ne.symm h3)))
      have := hmin t hs
      omega
  refine ⟨H.mem_c, fun u hu => ?_, ⟨?_, fun M => ?_⟩, ?_⟩
  · rw [H.verts] at hu
    rcases Finset.mem_insert.1 hu with rfl | hu
    · exact le_rfl
    · exact (H.lt u hu).le
  · rintro _ ⟨σ, hσ, k, rfl⟩
    have hs := h𝔖.1 σ hσ
    obtain ⟨P, Q, e1, e2, e3, e4⟩ := split σ hσ
    have aX := hs.arm (x, false) (OGraph.mem_starts.2 hx)
    have aY := hs.arm (y, true) (OGraph.mem_starts.2 hy)
    have aXm := aX.mem_verts hx
    have aYm := aY.mem_verts hy
    have aYn := aY.nodup
    have aYc := H.isChain aY.isChain
    rw [e1] at aYm aYn aYc
    have ewF2 : twoWord c x y k σ (c, false) = c :: ((y :: P) ++ [x]).reverse := by
      rw [wF2, e3]; simp
    have ewy1 : twoWord c x y k σ (y, true) = y :: x :: Q := by rw [wy1, e4]
    have pX : (y :: P ++ [x]) <+: (y :: P ++ x :: Q) := ⟨Q, by simp⟩
    have cE : ∀ u ∈ D.verts, SignOK E (c, true) u := fun u hu => signOK_true.2 (H.lt u hu)
    have starts_eq : ∀ f : Start V → ℕ, ∑ s ∈ E.starts, f s =
        f (c, true) + f (c, false) + (f (x, true) + f (x, false) + (f (y, true) + f (y, false) +
          ∑ s ∈ (D.verts.erase x).erase y ×ˢ (Finset.univ : Finset Bool), f s)) := by
      intro f
      rw [OGraph.starts, sum_starts_erase H.mem_c, H.verts, Finset.erase_insert H.new,
        sum_starts_erase hx, sum_starts_erase (Finset.mem_erase.2 ⟨hxy.symm, hy⟩)]
    have starts_eq' : ∀ f : Start V → ℕ, ∑ s ∈ D.starts, f s =
        (f (x, true) + f (x, false) + (f (y, true) + f (y, false) +
          ∑ s ∈ (D.verts.erase x).erase y ×ˢ (Finset.univ : Finset Bool), f s)) := by
      intro f
      rw [OGraph.starts,
        sum_starts_erase hx, sum_starts_erase (Finset.mem_erase.2 ⟨hxy.symm, hy⟩)]
    have xpos : twoWord c x y k σ (x, true) = σ (x, true) := by
      rw [wo k σ (x, true) hcx.symm (by simp [hxy]) (by simp) (by simp)]
      refine ite_eq_right fun h => ?_
      have := (hneg σ hσ (x, true) hx (by simp) h.2).2.2
      cases this
    refine isRelaxedSystem_of_sums (fun s hs' hf => ?_) (fun s hs' hf => ?_) (fun a b hab => ?_)
      fun v hv => ?_
    · have hs1 : s.1 ∈ insert c D.verts := H.verts ▸ OGraph.mem_starts.1 hs'
      by_cases q1 : s = (c, true)
      · rw [q1, wF1]
        have hh : (σ (x, false)).head? = some x := aX.1
        refine ⟨rfl, ?_, List.nodup_cons.2 ⟨fun h => H.new (aXm c h), aX.nodup⟩,
          fun u hu => cE u (aXm u hu)⟩
        have := H.isChain aX.isChain
        rw [aX.eq_cons] at this ⊢
        exact List.isChain_cons_cons.2 ⟨H.adj_cx, this⟩
      by_cases q2 : s = (c, false)
      · exact absurd q2 hf
      by_cases q3 : s = (y, true)
      · rw [q3, ewy1]
        have hm : ∀ u ∈ x :: Q, u ∈ y :: P ++ x :: Q := fun u hu => List.mem_append_right _ hu
        have hyn : y ∉ x :: Q := fun h =>
          (List.nodup_append.1 aYn).2.2 y (by simp) y h rfl
        refine ⟨rfl, List.isChain_cons_cons.2 ⟨H.adj_xy.symm, (List.isChain_append.1 aYc).2.1⟩,
          List.nodup_cons.2 ⟨hyn, (List.nodup_append.1 aYn).2.1⟩, fun u hu => ?_⟩
        have hu' : u ∈ x :: Q := hu
        have huD := aYm u (hm u hu')
        rw [signOK_true, H.rank y hy, H.rank u huD]
        exact hylt u huD fun e => hyn (e ▸ hu')
      by_cases q4 : s = (x, false)
      · rw [q4, wx0]
        refine ⟨rfl, by simp [H.adj_xy, H.adj_cy.symm], by simp [hxy, hcx.symm, hcy.symm],
          fun u hu => ?_⟩
        rw [signOK_false]
        rcases List.mem_cons.1 (show u ∈ [y, c] from hu) with rfl | hu
        · rw [H.rank _ hy, H.rank _ hx]; exact hylt x hx hxy
        · obtain rfl : u = c := by simpa using hu
          exact H.lt x hx
      by_cases q5 : s = (y, false)
      · rw [q5, wy0]
        cases k
        · refine ⟨rfl, by simp [H.adj_cy.symm], by simp [hcy.symm], fun u hu => ?_⟩
          obtain rfl : u = c := by simpa using hu
          exact signOK_false.2 (H.lt y hy)
        · exact IsArm.singleton (y, false)
      have hsc : s.1 ≠ c := by
        intro e
        obtain ⟨t, _ | _⟩ := s
        · exact q2 (Prod.ext e rfl)
        · exact q1 (Prod.ext e rfl)
      have hsD := (Finset.mem_insert.1 hs1).resolve_left hsc
      have harm := hs.arm s (OGraph.mem_starts.2 hsD)
      rw [wo k σ s hsc q3 q4 q5]
      split_ifs with q6
      · obtain ⟨-, -, h5⟩ := hneg σ hσ s hsD q5 q6.2
        refine (H.isArm hsD harm).append q6.2 (List.isChain_pair.2 H.adj_cy.symm) (by simp)
          (fun u hu h => ?_) fun u hu => ?_
        · obtain rfl : u = c := by simpa using hu
          exact H.new (harm.mem_verts hsD _ h)
        · obtain rfl : u = c := by simpa using hu
          obtain ⟨t, ε⟩ := s
          obtain rfl : ε = false := h5
          exact signOK_false.2 (H.lt t hsD)
      · exact H.isArm hsD harm
    · obtain rfl : s = (c, false) := hf
      rw [ewF2]
      refine ⟨rfl, ?_, List.nodup_cons.2 ⟨fun h => ?_, ?_⟩⟩
      · have : ((y :: P ++ [x]).reverse).IsChain E.graph.Adj := by
          refine List.isChain_reverse.2 ((aYc.prefix pX).imp fun _ _ h => h.symm)
        rw [List.reverse_append] at this ⊢
        exact List.isChain_cons_cons.2 ⟨H.adj_cx, this⟩
      · exact H.new (aYm c (pX.subset (List.mem_reverse.1 h)))
      · exact List.nodup_reverse.2 (aYn.sublist pX.sublist)
    · have hsum := relaxed_edge_sum_ite (Pair.isRelaxedSystem_of_isSystem hs ∅) a b
      have hrest : ∑ s ∈ (D.verts.erase x).erase y ×ˢ (Finset.univ : Finset Bool),
          ec (twoWord c x y k σ s) a b =
          ∑ s ∈ (D.verts.erase x).erase y ×ˢ (Finset.univ : Finset Bool), ec (σ s) a b +
          (if k then 1 else 0) * (if (a = y ∧ b = c) ∨ (a = c ∧ b = y) then 1 else 0) := by
        have hone : ∑ s ∈ (D.verts.erase x).erase y ×ˢ (Finset.univ : Finset Bool),
            lc (σ s) y = 1 := by
          have h3 := system_term_sum hs hy
          rw [starts_eq', σy0 σ hσ] at h3
          have h4 : lc (σ (x, true)) y = 0 := ite_eq_right fun h =>
            by have := (hneg σ hσ (x, true) hx (by simp) h).2.2; cases this
          have h5 : lc (σ (x, false)) y = 0 := ite_eq_right (h2 σ hσ)
          have h6 : lc (σ (y, true)) y = 0 := ite_eq_right fun h =>
            (hneg σ hσ (y, true) hy (by simp) h).1 rfl
          simp only [h4, h5, h6, lc_singleton, ite_true] at h3
          omega
        have h3 : ∀ s ∈ (D.verts.erase x).erase y ×ˢ (Finset.univ : Finset Bool),
            ec (twoWord c x y k σ s) a b = ec (σ s) a b + lc (σ s) y *
            ((if k then 1 else 0) * (if (a = y ∧ b = c) ∨ (a = c ∧ b = y) then 1 else 0)) := by
          intro s hs'
          obtain ⟨q1, q2⟩ := Finset.mem_erase.1 (mem_prod_univ.1 hs')
          obtain ⟨q2, q3⟩ := Finset.mem_erase.1 q2
          rw [wo k σ s (H.ne_of q3) (fun e => q1 (congrArg Prod.fst e))
            (fun e => q2 (congrArg Prod.fst e)) fun e => q1 (congrArg Prod.fst e)]
          exact ec_ite_concat _ _ _ _ _ _
        rw [Finset.sum_congr rfl h3, Finset.sum_add_distrib, ← Finset.sum_mul, hone, one_mul]
      rw [starts_eq, hrest, wF1, ewF2, ewy1, wx0, wy0, xpos, ec_cons_of_head aX.1,
        ec_cons_of_head (b := x) (by simp), ec_reverse]
      rw [starts_eq', σy0 σ hσ, e1, ec_append_cons] at hsum
      simp only [ec_cons_cons, ec_singleton] at hsum ⊢
      have hyck : ec (if k = true then [y] else [y, c]) a b =
          (if k then 0 else 1) * (if (a = y ∧ b = c) ∨ (a = c ∧ b = y) then 1 else 0) := by
        cases k <;> simp [ec_cons_cons]
      rw [hyck]
      have hnc : ∀ u, ¬ D.graph.Adj c u := fun u h => H.new (D.adj_mem h).1
      have hnc' : ∀ u, ¬ D.graph.Adj u c := fun u h => H.new (D.adj_mem h).2
      have hnadj' : ¬ D.graph.Adj y x := fun h => hnadj h.symm
      rcases (H.adj a b).1 hab with h | h | h | h
      · have n1 : ¬ ((a = c ∧ b = x) ∨ (a = x ∧ b = c)) := by
          rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact hnc _ h
          · exact hnc' _ h
        have n2 : ¬ ((a = y ∧ b = x) ∨ (a = x ∧ b = y)) := by
          rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact hnadj' h
          · exact hnadj h
        have n2' : ¬ ((a = x ∧ b = y) ∨ (a = y ∧ b = x)) := fun h => n2 h.symm
        have n3 : ¬ ((a = y ∧ b = c) ∨ (a = c ∧ b = y)) := by
          rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact hnc' _ h
          · exact hnc _ h
        rw [ite_eq_left h] at hsum
        simp only [n1, n2, n2', n3, ite_false]
        omega
      · have n0 : ¬ D.graph.Adj a b := by
          rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hnadj
          · exact hnadj'
        rw [ite_eq_right n0] at hsum
        rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp only [hxy, hxy.symm, hcx, hcy, hcx.symm, hcy.symm, true_and, and_true, false_and,
            and_false, or_false, false_or, or_self, ite_true, ite_false, and_self, or_true,
            true_or] <;> omega
      · have n0 : ¬ D.graph.Adj a b := by
          rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hnc _
          · exact hnc' _
        rw [ite_eq_right n0] at hsum
        rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp only [hxy, hxy.symm, hcx, hcy, hcx.symm, hcy.symm, true_and, and_true, false_and,
            and_false, or_false, false_or, or_self, ite_true, ite_false, and_self, or_true,
            true_or] <;> omega
      · have n0 : ¬ D.graph.Adj a b := by
          rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hnc _
          · exact hnc' _
        rw [ite_eq_right n0] at hsum
        rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases k <;>
          simp only [hxy, hxy.symm, hcx, hcy, hcx.symm, hcy.symm, true_and, and_true, false_and,
            and_false, or_false, false_or, or_self, ite_true, ite_false, and_self, or_true,
            true_or, Bool.false_eq_true] <;> omega
    · have hrest : ∀ s ∈ (D.verts.erase x).erase y ×ˢ (Finset.univ : Finset Bool),
          lc (twoWord c x y k σ s) v + (if k = true ∧ v = y then 1 else 0) * lc (σ s) y =
            lc (σ s) v + (if k = true ∧ v = c then 1 else 0) * lc (σ s) y := by
        intro s hs'
        obtain ⟨q1, q2⟩ := Finset.mem_erase.1 (mem_prod_univ.1 hs')
        obtain ⟨q2, q3⟩ := Finset.mem_erase.1 q2
        rw [wo k σ s (H.ne_of q3) (fun e => q1 (congrArg Prod.fst e))
          (fun e => q2 (congrArg Prod.fst e)) fun e => q1 (congrArg Prod.fst e)]
        exact lc_ite_concat k _ hcy v
      have hone : ∑ s ∈ (D.verts.erase x).erase y ×ˢ (Finset.univ : Finset Bool),
          lc (σ s) y = 1 := by
        have h3 := system_term_sum hs hy
        rw [starts_eq', σy0 σ hσ] at h3
        have h4 : lc (σ (x, true)) y = 0 := ite_eq_right fun h =>
          by have := (hneg σ hσ (x, true) hx (by simp) h).2.2; cases this
        have h5 : lc (σ (x, false)) y = 0 := ite_eq_right (h2 σ hσ)
        have h6 : lc (σ (y, true)) y = 0 := ite_eq_right fun h =>
          (hneg σ hσ (y, true) hy (by simp) h).1 rfl
        simp only [h4, h5, h6, lc_singleton, ite_true] at h3
        omega
      have hrest' := Finset.sum_congr rfl hrest
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        hone] at hrest'
      have l1 : lc (twoWord c x y k σ (c, true)) v = lc (σ (x, false)) v := by
        unfold lc; rw [wF1, getLast?_cons_of_head aX.1]
      have l2 : lc (twoWord c x y k σ (c, false)) v = if v = y then 1 else 0 :=
        lc_of_last (by rw [ewF2]; simp [List.getLast?_cons])
      have l3 : lc (twoWord c x y k σ (y, true)) v = lc (σ (y, true)) v := by
        unfold lc
        rw [ewy1, e1, List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_cons_cons]
      have l4 : lc (twoWord c x y k σ (x, false)) v = if v = c then 1 else 0 :=
        lc_of_last (by rw [wx0]; rfl)
      have l5 : lc (twoWord c x y k σ (y, false)) v = if v = (if k then y else c) then 1 else 0 :=
        lc_of_last (by rw [wy0]; cases k <;> rfl)
      rw [starts_eq, l1, l2, l3, l4, l5, xpos]
      rw [H.verts] at hv
      rcases Finset.mem_insert.1 hv with rfl | hv
      · have hzero : ∀ s ∈ D.starts, lc (σ s) v = 0 := fun s hs' => ite_eq_right fun h =>
          H.new ((hs.arm s hs').mem_verts (OGraph.mem_starts.1 hs') _ (List.mem_of_getLast? h))
        have h3 := Finset.sum_eq_zero hzero
        rw [starts_eq'] at h3
        cases k <;> simp only [hcy, ite_true, ite_false, true_and, false_and, and_true,
          Bool.false_eq_true, and_false, and_self] at hrest' ⊢ <;> omega
      · have hvc : v ≠ c := H.ne_of hv
        have h3 := system_term_sum hs hv
        rw [starts_eq', σy0 σ hσ, lc_singleton] at h3
        by_cases hvy : v = y <;> cases k <;> simp only [hvy, hvc, hcy.symm, ite_true, ite_false,
          true_and, false_and, and_true, Bool.false_eq_true, and_false, and_self] at hrest' h3 ⊢ <;>
          omega
  · -- the renaming `φ` of the ports
    let i₀ : Start V → Start V := fun s =>
      if s = (x, false) then (c, true) else if s = (y, false) then (c, false) else s
    let X : E.Port := ⟨(x, false), H.mem_of hx⟩
    let Y : E.Port := ⟨(y, false), H.mem_of hy⟩
    have hXY : X ≠ Y := fun e => hxy (congrArg (fun z : E.Port => z.1.1) e)
    have hi₀ : ∀ z : D.Port, (i₀ z.1).1 ∈ E.verts := by
      rintro ⟨s, hs⟩
      simp only [i₀]
      split_ifs
      · exact H.mem_c
      · exact H.mem_c
      · exact H.mem_of hs
    let i₁ : D.Port → E.Port := fun z => ⟨i₀ z.1, hi₀ z⟩
    have hi₁ : ∀ z, i₁ z ≠ X ∧ i₁ z ≠ Y := by
      rintro ⟨⟨t, ε⟩, ht⟩
      have ht' : t ≠ c := H.ne_of ht
      constructor <;>
      · intro e
        have := congrArg Subtype.val e
        simp only [i₁, i₀, X, Y] at this
        split_ifs at this <;> simp_all
    let i : D.Port → {z : E.Port // z ≠ X ∧ z ≠ Y} := fun z => ⟨i₁ z, hi₁ z⟩
    have hbij : Function.Bijective i := by
      constructor
      · rintro ⟨⟨t, ε⟩, ht⟩ ⟨⟨t', ε'⟩, ht'⟩ h
        have h3 : t ≠ c := H.ne_of ht
        have h3' : t' ≠ c := H.ne_of ht'
        have h4 : i₀ (t, ε) = i₀ (t', ε') := congrArg (fun z => z.1.1) h
        refine Subtype.ext ?_
        simp only [i₀] at h4 ⊢
        split_ifs at h4 <;> simp_all
      · rintro ⟨⟨⟨t, ε⟩, ht⟩, h3, h4⟩
        have ht' : t ∈ insert c D.verts := H.verts ▸ ht
        by_cases e : t = c
        · subst e
          cases ε
          · refine ⟨⟨(y, false), hy⟩, Subtype.ext (Subtype.ext ?_)⟩
            simp [i, i₁, i₀, hxy.symm]
          · refine ⟨⟨(x, false), hx⟩, Subtype.ext (Subtype.ext ?_)⟩
            simp [i, i₁, i₀]
        · refine ⟨⟨(t, ε), (Finset.mem_insert.1 ht').resolve_left e⟩, Subtype.ext (Subtype.ext ?_)⟩
          have h5 : ((t, ε) : Start V) ≠ (x, false) := fun e => h3 (Subtype.ext e)
          have h6 : ((t, ε) : Start V) ≠ (y, false) := fun e => h4 (Subtype.ext e)
          simp only [i, i₁, i₀, h5, h6, ite_false]
    let e : D.Port ≃ {z : E.Port // z ≠ X ∧ z ≠ Y} := Equiv.ofBijective i hbij
    have hei : ∀ z, (e z).1 = i₁ z := fun z => rfl
    have hie : ∀ w (hw : w ≠ X ∧ w ≠ Y), i₁ (e.symm ⟨w, hw⟩) = w := fun w hw => by
      rw [← hei, Equiv.apply_symm_apply]
    -- terminal vertices
    have hlast : ∀ (k) (σ) (_ : σ ∈ 𝔖) (z : D.Port),
        (twoWord c x y k σ (i₁ z).1).getLast? = (σ z.1).getLast? ∨
        (k = true ∧ (σ z.1).getLast? = some y ∧
          (twoWord c x y k σ (i₁ z).1).getLast? = some c) := by
      intro k σ hσ z
      obtain ⟨P, Q, e1, e2, e3, e4⟩ := split σ hσ
      have aX := (h𝔖.1 σ hσ).arm (x, false) (OGraph.mem_starts.2 hx)
      obtain ⟨s, hs⟩ := z
      change (twoWord c x y k σ (i₀ s)).getLast? = (σ s).getLast? ∨
        (k = true ∧ (σ s).getLast? = some y ∧ (twoWord c x y k σ (i₀ s)).getLast? = some c)
      by_cases q1 : s = (x, false)
      · left
        rw [q1, show i₀ (x, false) = (c, true) by simp [i₀], wF1, getLast?_cons_of_head aX.1]
      by_cases q2 : s = (y, false)
      · left
        rw [q2, show i₀ (y, false) = (c, false) by simp [i₀, hxy.symm], wF2, e3, σy0 σ hσ]
        simp [List.getLast?_cons]
      rw [show i₀ s = s by simp [i₀, q1, q2]]
      by_cases q3 : s = (y, true)
      · left
        rw [q3, wy1, e4, e1, List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_cons_cons]
      rw [wo k σ s (H.ne_of hs) q3 q1 q2]
      split_ifs with q4
      · exact Or.inr ⟨q4.1, q4.2, by simp⟩
      · exact Or.inl rfl
    have hX : ∀ k σ, (twoWord c x y k σ X.1).getLast? = some c := fun k σ => by
      change (twoWord c x y k σ (x, false)).getLast? = _
      rw [wx0]; rfl
    by_cases hM : M.mate X = Y
    · -- `{x⁻, y⁻} ∈ M`: the family `U'`
      let M₁ : PerfMatching D.Port := (M.removePair X Y hM).map e.symm
      obtain ⟨σ, hσ, hc⟩ := h𝔖.2 M₁
      refine ⟨_, ⟨σ, hσ, true, rfl⟩, ?_⟩
      have hs := h𝔖.1 σ hσ
      let F : D.Port := ⟨(y, false), hy⟩
      have hYl : (twoWord c x y true σ Y.1).getLast? = some y := by
        change (twoWord c x y true σ (y, false)).getLast? = _
        rw [wy0]; rfl
      have hFl : (twoWord c x y true σ (i₁ F).1).getLast? = some y := by
        change (twoWord c x y true σ (i₀ (y, false))).getLast? = _
        obtain ⟨P, Q, e1, e2, e3, e4⟩ := split σ hσ
        rw [show i₀ (y, false) = (c, false) by simp [i₀, hxy.symm], wF2, e3]
        simp [List.getLast?_cons]
      -- every port with terminal vertex `y` in `Σ` is connected to `F₂`
      have hyF : ∀ z : D.Port, (σ z.1).getLast? = some y →
          Rch (fun s : E.Port => (twoWord c x y true σ s.1).getLast?) M (i₁ z) (i₁ F) := by
        intro z hz
        rcases hlast true σ hσ z with h | ⟨-, -, h⟩
        · exact Rch.of_eq (by rw [h, hz, hFl])
        · refine (Rch.of_eq (y := X) (by rw [h, hX])).trans ((Rch.of_mate hM).trans
            (Rch.of_eq ?_))
          rw [hYl, hFl]
      refine famCloses_of_lift (M' := M₁) (t' := fun s : D.Port => (σ s.1).getLast?) i₁
        (fun w => ?_) (fun z z' hzz => ?_) (fun z => ?_) hc
      · by_cases h3 : w = X ∨ w = Y
        · have h4 : Rch (fun s : E.Port => (twoWord c x y true σ s.1).getLast?) M Y (i₁ F) :=
            Rch.of_eq (by rw [hYl, hFl])
          rcases h3 with rfl | rfl
          · exact ⟨F, (Rch.of_mate hM).trans h4⟩
          · exact ⟨F, h4⟩
        · push Not at h3
          exact ⟨e.symm ⟨w, h3⟩, by rw [hie w h3]; exact Rch.refl _⟩
      · by_cases h3 : (σ z.1).getLast? = some y
        · exact (hyF z h3).trans (hyF z' (hzz ▸ h3)).symm
        · refine Rch.of_eq ?_
          have h3' : (σ z'.1).getLast? ≠ some y := fun h => h3 (hzz.trans h)
          rcases hlast true σ hσ z with h | ⟨-, h, -⟩
          · rcases hlast true σ hσ z' with h' | ⟨-, h', -⟩
            · rw [h, h']; exact hzz
            · exact absurd h' h3'
          · exact absurd h h3
      · have : i₁ (M₁.mate z) = M.mate (i₁ z) := by
          simp only [M₁, map_mate, Equiv.symm_symm]
          rw [← hei, Equiv.apply_symm_apply, removePair_mate_val, hei]
        rw [this]
        exact Rch.mate _
    · -- `{x⁻, y⁻} ∉ M`: the family `U`
      let M₁ : PerfMatching D.Port := (M.joinPairs X Y hXY hM).map e.symm
      obtain ⟨σ, hσ, hc⟩ := h𝔖.2 M₁
      refine ⟨_, ⟨σ, hσ, false, rfl⟩, ?_⟩
      have hl : ∀ z : D.Port, (twoWord c x y false σ (i₁ z).1).getLast? = (σ z.1).getLast? := by
        intro z
        rcases hlast false σ hσ z with h | ⟨h, -⟩
        · exact h
        · cases h
      have hYl : (twoWord c x y false σ Y.1).getLast? = some c := by
        change (twoWord c x y false σ (y, false)).getLast? = _
        rw [wy0]; rfl
      have hXYr : Rch (fun s : E.Port => (twoWord c x y false σ s.1).getLast?) M X Y :=
        Rch.of_eq (by rw [hX, hYl])
      have hMX : M.mate X ≠ X ∧ M.mate X ≠ Y := ⟨M.mate_ne X, hM⟩
      have hMY : M.mate Y ≠ X ∧ M.mate Y ≠ Y := ⟨fun h => hM (M.mate_eq_comm.1 h), M.mate_ne Y⟩
      refine famCloses_of_lift (M' := M₁) (t' := fun s : D.Port => (σ s.1).getLast?) i₁
        (fun w => ?_) (fun z z' hzz => ?_) (fun z => ?_) hc
      · by_cases h3 : w = X ∨ w = Y
        · have h4 : Rch (fun s : E.Port => (twoWord c x y false σ s.1).getLast?) M X
              (i₁ (e.symm ⟨_, hMX⟩)) := by rw [hie _ hMX]; exact Rch.mate X
          rcases h3 with rfl | rfl
          · exact ⟨_, h4⟩
          · exact ⟨_, hXYr.symm.trans h4⟩
        · push Not at h3
          exact ⟨e.symm ⟨w, h3⟩, by rw [hie w h3]; exact Rch.refl _⟩
      · exact Rch.of_eq (by rw [hl, hl]; exact hzz)
      · have h5 : i₁ (M₁.mate z) = ((M.joinPairs X Y hXY hM).mate (e z)).1 := by
          simp only [M₁, map_mate, Equiv.symm_symm]
          rw [← hei, Equiv.apply_symm_apply]
        rw [h5]
        by_cases h6 : M.mate (i₁ z) = X
        · have h7 : e z = ⟨M.mate X, hMX⟩ := Subtype.ext (by
            rw [hei]; exact (M.mate_eq_comm.1 h6).symm)
          rw [h7, joinPairs_mate_left]
          exact (Rch.of_mate h6).trans (hXYr.trans (Rch.mate Y))
        by_cases h7 : M.mate (i₁ z) = Y
        · have h8 : e z = ⟨M.mate Y, hMY⟩ := Subtype.ext (by
            rw [hei]; exact (M.mate_eq_comm.1 h7).symm)
          rw [h8, joinPairs_mate_right]
          exact (Rch.of_mate h7).trans (hXYr.symm.trans (Rch.mate X))
        · rw [joinPairs_mate_of_ne M hXY hM (e z) h6 h7, hei]
          exact Rch.mate _
  · rintro _ ⟨σ, hσ, k, rfl⟩
    have aX := (h𝔖.1 σ hσ).arm (x, false) (OGraph.mem_starts.2 hx)
    rw [wF1, wF2, aX.eq_cons]
    constructor <;> simp

/-- In every member of the strong double system of Lemma `double:two` the start `x⁻` is an arrival
with the path `x y c`. -/
theorem twoWord_x (hcx : c ≠ x) (k : Bool) :
    twoWord c x y k σ (x, false) = [x, y, c] := by simp [twoWord, hcx.symm]

/-- The path at a start other than `F₁, F₂, x⁻, y⁻, y⁺` is `Σ_s`, except possibly for the start whose
arm in `Σ` ends at `y`. -/
theorem twoWord_other {s : Start V} {k : Bool} (h1 : s.1 ≠ c) (h2 : s.1 ≠ y) (h3 : s ≠ (x, false))
    (h4 : (σ s).getLast? ≠ some y) : twoWord c x y k σ s = σ s := by
  have h5 : s ≠ (c, true) := fun e => h1 (congrArg Prod.fst e)
  have h6 : s ≠ (c, false) := fun e => h1 (congrArg Prod.fst e)
  have h7 : s ≠ (y, true) := fun e => h2 (congrArg Prod.fst e)
  have h8 : s ≠ (y, false) := fun e => h2 (congrArg Prod.fst e)
  simp [twoWord, h3, h4, h5, h6, h7, h8]

end Eppdc.Double
