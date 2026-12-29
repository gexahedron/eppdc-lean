module

public import Eppdc.Double.Count

/-!
# Universal vertices (Section `s:universal`)

`first_arm_nontrivial`: if a vertex `u` is adjacent to all other vertices and `v ≠ u` is the smallest
vertex, then the arm at `v⁺` visits `u` in every system; in particular it is nontrivial.
-/

@[expose] public section

namespace Eppdc.Leaf

open Eppdc Double

universe u

variable {V : Type u} [DecidableEq V] {D : OGraph V} {σ : Start V → List V}

/-- `1` if the word begins at `u`, and `0` otherwise. -/
def hc (w : List V) (u : V) : ℕ := if w.head? = some u then 1 else 0

/-- A path through `u` contains two edges at `u`, diminished by one if `u` is its first vertex and by
one if `u` is its last vertex. -/
theorem sum_ec {S : Finset V} {u : V} {w : List V} (hn : w.Nodup)
    (hS : ∀ a ∈ w, a ≠ u → a ∈ S) :
    ∑ a ∈ S, ec w u a + hc w u + lc w u = 2 * if u ∈ w then 1 else 0 := by
  induction w with
  | nil => simp [hc, lc]
  | cons a l ih =>
    cases l with
    | nil =>
      by_cases h : u = a
      · subst h; simp [hc, lc]
      · simp [hc, lc, h, Ne.symm h]
    | cons b l =>
      have h1 := ih (List.nodup_cons.1 hn).2 fun c hc => hS c (List.mem_cons_of_mem _ hc)
      have hlc : lc (a :: b :: l) u = lc (b :: l) u := by simp [lc]
      have hab : a ≠ b := fun e => (List.nodup_cons.1 hn).1 (e ▸ List.mem_cons_self)
      have hal : a ∉ b :: l := (List.nodup_cons.1 hn).1
      have h2 : ∑ c ∈ S, ec (a :: b :: l) u c = ∑ c ∈ S, ec (b :: l) u c +
          ((if u = a then 1 else 0) + if u = b then 1 else 0) := by
        simp only [ec_cons_cons, Finset.sum_add_distrib]
        rw [add_comm]
        congr 1
        by_cases ha : u = a
        · subst ha
          have hb : b ∈ S := hS b (by simp) hab.symm
          have : ∀ c, ((u = u ∧ c = b) ∨ (u = b ∧ c = u)) ↔ c = b := fun c => by simp [hab]
          simp [hab, hb]
        · by_cases hb : u = b
          · subst hb
            have ha' : a ∈ S := hS a (by simp) hab
            simp [ha, ha']
          · simp [ha, hb]
      rw [h2, hlc]
      by_cases ha : u = a
      · subst ha
        have e1 : hc (b :: l) u = 0 := by simp [hc, hab.symm]
        have e2 : hc (u :: b :: l) u = 1 := by simp [hc]
        have e3 : (if u ∈ b :: l then 1 else 0) = 0 := ite_eq_right hal
        rw [e1, e3] at h1
        rw [e2, ite_eq_left rfl, ite_eq_right hab, ite_eq_left List.mem_cons_self]
        omega
      · have e2 : hc (a :: b :: l) u = 0 := by simp [hc, Ne.symm ha]
        have e1 : hc (b :: l) u = if u = b then 1 else 0 := by simp [hc, eq_comm]
        have e3 : (if u ∈ a :: b :: l then 1 else 0) = if u ∈ b :: l then 1 else 0 := by
          refine if_congr ?_ rfl rfl
          rw [List.mem_cons]; simp only [ha, false_or]
        rw [e2, e3, ite_eq_right ha, ← h1, e1]
        omega

/-- **Section `s:universal`**, in the form used in the paper: the arm at the start `v⁺` of the
smallest vertex `v` visits a vertex `u ≠ v` that is adjacent to all others. -/
theorem first_arm_visits (hσ : IsSystem D σ) {u v : V} (hu : u ∈ D.verts) (hv : v ∈ D.verts)
    (huv : u ≠ v) (hmin : ∀ w ∈ D.verts, D.rank v ≤ D.rank w)
    (huniv : ∀ w ∈ D.verts, w ≠ u → D.graph.Adj u w) : u ∈ σ (v, true) := by
  by_contra hcon
  have harm : ∀ s ∈ D.starts, IsArm D s (σ s) := hσ.arm
  let m : Start V → ℕ := fun s => if u ∈ σ s then 1 else 0
  have hsum : ∑ s ∈ D.starts, (∑ a ∈ D.verts.erase u, ec (σ s) u a + hc (σ s) u + lc (σ s) u) =
      ∑ s ∈ D.starts, 2 * m s := Finset.sum_congr rfl fun s hs =>
    sum_ec (harm s hs).nodup fun a ha hau => Finset.mem_erase.2
      ⟨hau, (harm s hs).mem_verts (OGraph.mem_starts.1 hs) a ha⟩
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm,
    system_term_sum hσ hu, ← Finset.mul_sum] at hsum
  have h1 : ∑ a ∈ D.verts.erase u, ∑ s ∈ D.starts, ec (σ s) u a = (D.verts.card - 1) * 2 := by
    rw [Finset.sum_congr rfl fun a ha => system_edge_sum hσ
      (huniv a (Finset.mem_erase.1 ha).2 (Finset.mem_erase.1 ha).1), Finset.sum_const,
      Finset.card_erase_of_mem hu, smul_eq_mul]
  have h2 : ∑ s ∈ D.starts, hc (σ s) u = 2 := by
    have e : ∀ s ∈ D.starts, hc (σ s) u = if s.1 = u then 1 else 0 := fun s hs => by
      simp [hc, (harm s hs).head?]
    rw [Finset.sum_congr rfl e]
    change ∑ s ∈ D.verts ×ˢ (Finset.univ : Finset Bool), _ = 2
    rw [Finset.sum_product, Finset.sum_congr rfl fun x _ => (by split <;> simp :
      ∑ b : Bool, (if ((x, b) : Start V).1 = u then 1 else 0) = if x = u then 2 else 0)]
    simp [hu]
  rw [h1, h2] at hsum
  have h3 : ∑ s ∈ D.starts, m s = ∑ w ∈ D.verts, (m (w, true) + m (w, false)) := by
    change ∑ s ∈ D.verts ×ˢ (Finset.univ : Finset Bool), _ = _
    rw [Finset.sum_product]
    simp
  have hm1 : ∀ s, m s ≤ 1 := fun s => by simp only [m]; split <;> omega
  have hvis : ∀ s ∈ D.starts, s.1 ≠ u → u ∈ σ s → SignOK D s u := fun s hs hsu h => by
    have h4 := harm s hs
    rw [h4.eq_cons] at h
    exact h4.sign u ((List.mem_cons.1 h).resolve_left hsu.symm)
  have h4 : ∀ w ∈ (D.verts.erase u).erase v, m (w, true) + m (w, false) ≤ 1 := by
    intro w hw
    simp only [Finset.mem_erase] at hw
    by_contra h5
    have h6 := hm1 (w, true)
    have h7 := hm1 (w, false)
    have h8 : u ∈ σ (w, true) := by
      by_contra h; have : m (w, true) = 0 := ite_eq_right h
      omega
    have h9 : u ∈ σ (w, false) := by
      by_contra h; have : m (w, false) = 0 := ite_eq_right h
      omega
    have k1 := signOK_true.1 (hvis (w, true) (by simpa using hw.2.2) hw.2.1 h8)
    have k2 := signOK_false.1 (hvis (w, false) (by simpa using hw.2.2) hw.2.1 h9)
    omega
  have h5 : m (v, true) + m (v, false) = 0 := by
    have k1 : m (v, true) = 0 := ite_eq_right hcon
    have k2 : m (v, false) = 0 := ite_eq_right fun h => by
      have := signOK_false.1 (hvis (v, false) (by simpa using hv) huv.symm h)
      have := hmin u hu
      omega
    omega
  have hvu : v ∈ D.verts.erase u := Finset.mem_erase.2 ⟨huv.symm, hv⟩
  have h6 := Finset.sum_le_card_nsmul _ _ 1 h4
  rw [h3, ← Finset.add_sum_erase _ _ hu, ← Finset.add_sum_erase _ _ hvu, h5] at hsum
  rw [Finset.card_erase_of_mem hvu, Finset.card_erase_of_mem hu, smul_eq_mul, mul_one] at h6
  have h7 := hm1 (u, true)
  have h8 := hm1 (u, false)
  have h9 : 2 ≤ D.verts.card := by
    have := Finset.card_pos.2 ⟨v, hvu⟩
    rw [Finset.card_erase_of_mem hu] at this
    omega
  omega

end Eppdc.Leaf
