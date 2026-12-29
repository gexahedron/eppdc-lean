module

public import Eppdc.Double.Count

/-!
# Cutting an arm (Lemma `double:cut`)

* `IsAddEdge E E' a b`: the ordered graph `E'` arises from `E` by adding the edge `ab`.
* `cutWord a b v z σ`: the family `U^z`.
* `strongDouble_cut`: Lemma `double:cut`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Eppdc.Double

open Eppdc.Joining PerfMatching

universe u

variable {V : Type u} [DecidableEq V] {E E' : OGraph V} {v z : V} {a b : Start V}
  {σ : Start V → List V} {𝔖 : Set (Start V → List V)}

/-- The ordered graph `E'` arises from `E` by adding the edge `pq`. -/
structure IsAddEdge (E E' : OGraph V) (p q : V) : Prop where
  verts : E'.verts = E.verts
  rank : E'.rank = E.rank
  adj : ∀ u w, E'.graph.Adj u w ↔ E.graph.Adj u w ∨ (u = p ∧ w = q) ∨ (u = q ∧ w = p)

/-- The family `U^z` of Lemma `double:cut`. -/
def cutWord (a b : Start V) (v z : V) (σ : Start V → List V) (s : Start V) : List V :=
  if s = a then σ a ++ (σ b).dropWhile (fun u => decide (u ≠ z))
    else if s = b then (σ b).takeWhile (fun u => decide (u ≠ z)) ++ [z, v] else σ s

/-- A word that contains `z` is cut at the first occurrence of `z`. -/
theorem cut_at {w : List V} (hz : z ∈ w) : ∃ P Q, w = P ++ z :: Q ∧ z ∉ P ∧
    w.takeWhile (fun u => decide (u ≠ z)) = P ∧ w.dropWhile (fun u => decide (u ≠ z)) = z :: Q := by
  induction w with
  | nil => simp at hz
  | cons x w ih =>
    by_cases h : x = z
    · subst h
      exact ⟨[], w, by simp, by simp, by simp, by simp⟩
    · obtain ⟨P, Q, h1, h2, h3, h4⟩ := ih ((List.mem_cons.1 hz).resolve_left (Ne.symm h))
      refine ⟨x :: P, Q, by rw [h1]; rfl, ?_, ?_, ?_⟩
      · simp [Ne.symm h, h2]
      · rw [List.takeWhile_cons_of_pos (by simp [h]), h3]
      · rw [List.dropWhile_cons_of_pos (by simp [h]), h4]

/-- Splitting off two starts in a sum. -/
theorem sum_two {T : Finset (Start V)} (ha : a ∈ T) (hb : b ∈ T) (hab : a ≠ b)
    (f : Start V → ℕ) : ∑ s ∈ T, f s = f a + f b + ∑ s ∈ (T.erase a).erase b, f s := by
  rw [← Finset.add_sum_erase T f ha, ← Finset.add_sum_erase (T.erase a) f
    (Finset.mem_erase.2 ⟨hab.symm, hb⟩), add_assoc]

/-- The sum of the inventories of a relaxed system. -/
theorem relaxed_edge_sum_ite {free : Set (Start V)} (hσ : IsRelaxedSystem E free σ) (u w : V)
    [Decidable (E.graph.Adj u w)] :
    ∑ s ∈ E.starts, ec (σ s) u w = if E.graph.Adj u w then 2 else 0 := by
  split_ifs with h
  · exact relaxed_edge_sum hσ h
  · refine Finset.sum_eq_zero fun s hs => ?_
    by_contra h0
    exact h ((ec_pos_iff.1 (Nat.pos_of_ne_zero h0)).rel
      (relaxed_isPath hσ (OGraph.mem_starts.1 hs)).2.1)

namespace IsAddEdge

variable {p q : V} (H : IsAddEdge E E' p q)
include H

theorem starts : E'.starts = E.starts := by rw [OGraph.starts, OGraph.starts, H.verts]

theorem signOK {s : Start V} {u : V} : SignOK E' s u ↔ SignOK E s u := by
  unfold SignOK; rw [H.rank]

theorem isChain {w : List V} (h : w.IsChain E.graph.Adj) : w.IsChain E'.graph.Adj :=
  h.imp fun _ _ h => (H.adj _ _).2 (Or.inl h)

theorem isPathFrom {w : List V} {x : V} (h : IsPathFrom E x w) : IsPathFrom E' x w :=
  ⟨h.1, H.isChain h.2.1, h.2.2⟩

theorem isArm {w : List V} {s : Start V} (h : IsArm E s w) : IsArm E' s w :=
  ⟨h.1, H.isChain h.isChain, h.nodup, fun u hu => H.signOK.2 (h.sign u hu)⟩

end IsAddEdge

/-- **Lemma `double:cut` (Cutting an arm).**  Let `𝔖` be a strong double system on `v, D`, encoded
on `E`, let `a = i⁻` and `b = j⁻` be different negative starts of `D`, and let `z` be a vertex of `D`
that is not adjacent to `v`.  Suppose that in every member `a` is an arrival, that the path at `b`
contains `z` and does not contain `v`, and that the letters of the part `zQ` of this path are
smaller than `i` and do not occur on the path at `a`.  Then the families `U^z` form a strong double
system for the graph with the additional edge `vz`. -/
theorem strongDouble_cut (H : IsAddEdge E E' v z) (h𝔖 : StrongDouble E v 𝔖) {i j : V}
    (hi : i ∈ E.verts) (hj : j ∈ E.verts) (hiv : i ≠ v) (hjv : j ≠ v) (hij : i ≠ j)
    (hz : z ∈ E.verts) (hzv : z ≠ v) (hvz : ¬ E.graph.Adj v z)
    (ha : ∀ σ ∈ 𝔖, (σ (i, false)).getLast? = some v)
    (hb : ∀ σ ∈ 𝔖, z ∈ σ (j, false) ∧ v ∉ σ (j, false))
    (hQ : ∀ σ ∈ 𝔖, ∀ u ∈ (σ (j, false)).dropWhile (fun u => decide (u ≠ z)),
      E.rank u < E.rank i ∧ u ∉ σ (i, false)) :
    StrongDouble E' v (cutWord (i, false) (j, false) v z '' 𝔖) := by
  obtain ⟨hv, hmin, ⟨hrel, hcl⟩, hlen⟩ := h𝔖
  have hab : ((i, false) : Start V) ≠ (j, false) := fun e => hij (congrArg Prod.fst e)
  have hlt : ∀ u ∈ E.verts, u ≠ v → E.rank v < E.rank u := fun u hu h =>
    lt_of_le_of_ne (hmin u hu) (rank_ne hv hu (Ne.symm h))
  have w1 : ∀ σ : Start V → List V, cutWord (i, false) (j, false) v z σ (v, true) = σ (v, true) :=
    fun σ => by simp [cutWord]
  have w2 : ∀ σ : Start V → List V, cutWord (i, false) (j, false) v z σ (v, false) = σ (v, false) :=
    fun σ => by simp [cutWord, hiv.symm, hjv.symm]
  -- the last letters of the new words
  have hlastA : ∀ σ ∈ 𝔖, (cutWord (i, false) (j, false) v z σ (i, false)).getLast? =
      (σ (j, false)).getLast? := by
    intro σ hσ
    obtain ⟨P, Q, h1, -, -, h4⟩ := cut_at (hb σ hσ).1
    simp only [cutWord, ite_true, h4]
    rw [h1, List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_append_of_ne_nil _ (by simp)]
  have hlastB : ∀ σ ∈ 𝔖, (cutWord (i, false) (j, false) v z σ (j, false)).getLast? =
      (σ (i, false)).getLast? := by
    intro σ hσ
    rw [ha σ hσ]
    simp [cutWord, hij.symm]
  have hother : ∀ σ : Start V → List V, ∀ s, s ≠ (i, false) → s ≠ (j, false) →
      cutWord (i, false) (j, false) v z σ s = σ s := fun σ s h h' => by simp [cutWord, h, h']
  refine ⟨H.verts ▸ hv, fun u hu => ?_, ⟨?_, fun M => ?_⟩, ?_⟩
  · rw [H.rank]; exact hmin u (H.verts ▸ hu)
  · rintro _ ⟨σ, hσ, rfl⟩
    have hr := hrel σ hσ
    have hai : (i, false) ∈ E.starts := OGraph.mem_starts.2 hi
    have hbj : (j, false) ∈ E.starts := OGraph.mem_starts.2 hj
    have armA := hr.arm (i, false) hai (by simp [hiv])
    have armB := hr.arm (j, false) hbj (by simp [hjv])
    obtain ⟨P, Q, h1, h2, h3, h4⟩ := cut_at (hb σ hσ).1
    have hvB := (hb σ hσ).2
    have hQ' := hQ σ hσ
    rw [h4] at hQ'
    have eA : cutWord (i, false) (j, false) v z σ (i, false) = σ (i, false) ++ z :: Q := by
      simp only [cutWord, ite_true, h4]
    have eB : cutWord (i, false) (j, false) v z σ (j, false) = (P ++ [z]) ++ [v] := by
      simp only [cutWord, h3, hab.symm, ite_true, ite_false]; simp
    have vzAdj : E'.graph.Adj v z := (H.adj _ _).2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
    have armB' : IsArm E (j, false) ((P ++ [z]) ++ Q) := by
      have : (P ++ [z]) ++ Q = σ (j, false) := by rw [h1]; simp
      rw [this]; exact armB
    have hPz := armB'.of_append (by simp)
    refine isRelaxedSystem_of_sums (fun s hs hf => ?_) (fun s hs hf => ?_) (fun x y hxy => ?_)
      fun x hx => ?_
    · rw [H.starts] at hs
      by_cases e1 : s = (i, false)
      · rw [e1, eA]
        refine (H.isArm armA).append (ha σ hσ) (List.isChain_cons_cons.2 ⟨vzAdj, ?_⟩) ?_
          (fun u hu => (hQ' u hu).2) fun u hu => H.signOK.2 (signOK_false.2 (hQ' u hu).1)
        · have := armB.isChain
          rw [h1] at this
          exact H.isChain (List.isChain_append.1 this).2.1
        · have := armB.nodup
          rw [h1] at this
          exact (List.nodup_append.1 this).2.1
      by_cases e2 : s = (j, false)
      · rw [e2, eB]
        refine (H.isArm hPz).append (b := z) (by simp) (List.isChain_pair.2 vzAdj.symm)
          (by simp) (fun u hu h => ?_) fun u hu => H.signOK.2 (signOK_false.2 ?_)
        · obtain rfl : u = v := by simpa using hu
          exact hvB (by rw [h1]; simp at h ⊢; tauto)
        · obtain rfl : u = v := by simpa using hu
          exact hlt j hj hjv
      · rw [hother σ s e1 e2]
        exact H.isArm (hr.arm s hs hf)
    · rw [H.starts] at hs
      obtain rfl : s = (v, false) := hf
      rw [w2]
      exact H.isPathFrom (hr.path _ hs rfl)
    · classical
      have hsum := relaxed_edge_sum_ite hr x y
      rw [H.starts, sum_two hai hbj hab]
      rw [sum_two hai hbj hab] at hsum
      have key : ∑ s ∈ (E.starts.erase (i, false)).erase (j, false),
          ec (cutWord (i, false) (j, false) v z σ s) x y =
          ∑ s ∈ (E.starts.erase (i, false)).erase (j, false), ec (σ s) x y := by
        refine Finset.sum_congr rfl fun s hs => ?_
        obtain ⟨h5, h6⟩ := Finset.mem_erase.1 hs
        rw [hother σ s (Finset.mem_erase.1 h6).1 h5]
      rw [key, eA, eB, ec_append_of_last (ha σ hσ), ec_cons_cons,
        ec_concat_of_last (b := z) (by simp)]
      rw [h1, ec_append_cons] at hsum
      rcases (H.adj x y).1 hxy with h | h
      · have hn : ¬ ((x = v ∧ y = z) ∨ (x = z ∧ y = v)) := by
          rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact hvz h
          · exact hvz h.symm
        rw [ite_eq_left h] at hsum
        rw [ite_eq_right hn, ite_eq_right (fun h => hn h.symm)]
        omega
      · have hn : ¬ E.graph.Adj x y := by
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hvz
          · exact fun h => hvz h.symm
        rw [ite_eq_right hn] at hsum
        rw [ite_eq_left h, ite_eq_left h.symm]
        omega
    · have hx' : x ∈ E.verts := H.verts ▸ hx
      have hsum := relaxed_term_sum hr hx'
      rw [H.starts, sum_two hai hbj hab]
      rw [sum_two hai hbj hab] at hsum
      have key : ∑ s ∈ (E.starts.erase (i, false)).erase (j, false),
          lc (cutWord (i, false) (j, false) v z σ s) x =
          ∑ s ∈ (E.starts.erase (i, false)).erase (j, false), lc (σ s) x := by
        refine Finset.sum_congr rfl fun s hs => ?_
        obtain ⟨h5, h6⟩ := Finset.mem_erase.1 hs
        rw [hother σ s (Finset.mem_erase.1 h6).1 h5]
      have k1 : lc (cutWord (i, false) (j, false) v z σ (i, false)) x = lc (σ (j, false)) x := by
        unfold lc; rw [hlastA σ hσ]
      have k2 : lc (cutWord (i, false) (j, false) v z σ (j, false)) x = lc (σ (i, false)) x := by
        unfold lc; rw [hlastB σ hσ]
      rw [key, k1, k2]
      omega
  · -- the interchange `τ` of the names `a` and `b`
    let pA : E.Port := ⟨(i, false), hi⟩
    let pB : E.Port := ⟨(j, false), hj⟩
    let id' : E.Port ≃ E'.Port := Equiv.subtypeEquivRight fun s => by rw [H.verts]
    have hid : ∀ s, (id' s).1 = s.1 := fun s => rfl
    let e : E.Port ≃ E'.Port := (Equiv.swap pA pB).trans id'
    obtain ⟨σ, hσ, hc⟩ := hcl (M.map e.symm)
    refine ⟨_, ⟨σ, hσ, rfl⟩, ?_⟩
    have := (famCloses_map e (t := fun s : E.Port => (σ s.1).getLast?)
      (t' := fun s : E'.Port => (cutWord (i, false) (j, false) v z σ s.1).getLast?) (fun s => ?_)
      (M.map e.symm)).2 hc
    · rwa [map_map_symm] at this
    · change (cutWord (i, false) (j, false) v z σ (Equiv.swap pA pB s).1).getLast? = _
      by_cases h1 : s = pA
      · rw [h1, Equiv.swap_apply_left]; exact hlastB σ hσ
      by_cases h2 : s = pB
      · rw [h2, Equiv.swap_apply_right]; exact hlastA σ hσ
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2, hother σ s.1 (fun e => h1 (Subtype.ext e))
          fun e => h2 (Subtype.ext e)]
  · rintro _ ⟨σ, hσ, rfl⟩
    rw [w1, w2]
    exact hlen σ hσ

/-- In every member of the strong double system of Lemma `double:cut` the start `b = j⁻` is an
arrival with the path `P' z v`. -/
theorem cutWord_b {i j : V} (hij : i ≠ j) {P Q : List V} (hz : z ∉ P)
    (h : σ (j, false) = P ++ z :: Q) :
    cutWord (i, false) (j, false) v z σ (j, false) = P ++ [z, v] := by
  have : (σ (j, false)).takeWhile (fun u => decide (u ≠ z)) = P := by
    rw [h, List.takeWhile_append_of_pos fun u hu => by
      simp only [ne_eq, decide_not, Bool.not_eq_true', decide_eq_false_iff_not]
      exact fun e => hz (e ▸ hu)]
    simp
  simp only [cutWord, this]
  simp [hij.symm]

/-- The paths at the other starts are not changed. -/
theorem cutWord_other {s : Start V} (h : s ≠ a) (h' : s ≠ b) : cutWord a b v z σ s = σ s := by
  simp [cutWord, h, h']

end Eppdc.Double
