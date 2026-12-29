module

public import Eppdc.CutsStatements
public import Eppdc.TwoConn.Orders

/-!
# A new leaf (Lemma `cuts:leaf-order`)

* `exists_leaf_of_card_le_three`: a connected graph `K` with two or three vertices that is not a
  triangle, with a new leaf `w`, has a further leaf.
* `leafOrder`: Lemma `cuts:leaf-order`.
-/

@[expose] public section

namespace Eppdc.Cuts

open SimpleGraph Joining TwoConn

universe u

variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {K : Finset V} {w c : V}

/-- Let `K` be connected with two or three vertices and not a triangle, and let `w ∉ K` have the
only neighbour `c` in `K`.  Then the graph on `K ∪ {w}` has a leaf different from `w`. -/
theorem exists_leaf_of_card_le_three (hK : Conn G K) (h2 : 2 ≤ K.card) (h3 : K.card ≤ 3)
    (htri : ¬ (K.card = 3 ∧ ∀ a ∈ K, ∀ b ∈ K, a ≠ b → G.Adj a b)) (hw : w ∉ K) (hc : c ∈ K)
    (hwc : G.Adj w c) (hleaf : ∀ a ∈ K, G.Adj w a → a = c) :
    ∃ s ∈ K, IsLeafIn G (insert w K) s := by
  have hcard : (K.erase c).card = 1 ∨ (K.erase c).card = 2 := by
    rw [Finset.card_erase_of_mem hc]; omega
  have hins : insert c (K.erase c) = K := Finset.insert_erase hc
  rcases hcard with h | h
  · obtain ⟨d, hd⟩ := Finset.card_eq_one.1 h
    have hdc : d ≠ c := (Finset.mem_erase.1 (hd.symm ▸ Finset.mem_singleton_self d :
      d ∈ K.erase c)).1
    rw [hd] at hins
    subst hins
    obtain ⟨u, hu, v, hv, h1, h4, h5⟩ := hK.exists_adj (· = d) (a := d) (b := c) (by simp) rfl hc
      hdc.symm
    subst h1
    have hvc : v = c := by simpa [h4] using hv
    subst hvc
    have hwd : ¬ G.Adj u w := fun h' => hdc (hleaf u hu h'.symm)
    exact ⟨u, hu, v, by simp, by simp [h5, hwd, hwc.ne, hdc]⟩
  · obtain ⟨a, b, hab, hd⟩ := Finset.card_eq_two.1 h
    rw [hd] at hins
    subst hins
    have hne : ∀ x ∈ ({a, b} : Finset V), x ≠ c := fun x hx => by
      rw [← hd] at hx; exact (Finset.mem_erase.1 hx).1
    have hac : a ≠ c := hne a (by simp)
    have hbc : b ≠ c := hne b (by simp)
    have hwa : ¬ G.Adj a w := fun h' => hac (hleaf a (by simp) h'.symm)
    have hwb : ¬ G.Adj b w := fun h' => hbc (hleaf b (by simp) h'.symm)
    have hcard3 : (insert c {a, b} : Finset V).card = 3 :=
      Finset.card_eq_three.2 ⟨c, a, b, hac.symm, hbc.symm, hab, rfl⟩
    by_cases h1 : G.Adj c a <;> by_cases h2' : G.Adj c b <;> by_cases h4 : G.Adj a b
    · refine absurd ⟨hcard3, ?_⟩ htri
      simp [h1, h2', h4, h1.symm, h2'.symm, h4.symm]
    · exact ⟨a, by simp, c, by simp, by simp [h1.symm, h4, hwa, hwc.ne, hac, hbc]⟩
    · exact ⟨b, by simp, a, by simp, by
        have k1 : ¬ G.Adj b c := fun h => h2' h.symm
        have k2 : w ≠ a := fun e => hw (by simp [e])
        simp [h4.symm, k1, hwb, hab.symm, hac.symm, k2]⟩
    · obtain ⟨u, hu, v, hv, k1, k2, k3⟩ := hK.exists_adj (· = b) (a := b) (b := c) (by simp) rfl hc
        hbc.symm
      subst k1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact absurd k3.symm h2'
      · exact absurd k3.symm h4
      · exact absurd rfl k2
    · exact ⟨a, by simp, b, by simp, by
        have k1 : ¬ G.Adj a c := fun h => h1 h.symm
        have k2 : w ≠ b := fun e => hw (by simp [e])
        simp [h4, k1, hwa, hab, hbc.symm, k2]⟩
    · obtain ⟨u, hu, v, hv, k1, k2, k3⟩ := hK.exists_adj (· = a) (a := a) (b := c) (by simp) rfl hc
        hac.symm
      subst k1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact absurd k3.symm h1
      · exact absurd rfl k2
      · exact absurd k3 h4
    all_goals
      obtain ⟨u, hu, v, hv, k1, k2, k3⟩ := hK.exists_adj (· = c) (a := c) (b := a) hc rfl (by simp)
        hac
      subst k1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact absurd rfl k2
      · exact absurd k3 h1
      · exact absurd k3 h2'

/-- **Lemma `cuts:leaf-order` (A new leaf).**  Let `K` be a connected graph with
`2 ≤ |K| ≤ n - 2` that is not a triangle, and let `w ∉ K` have exactly one neighbour in `K`.  Under
the induction hypothesis for graphs with fewer than `n` vertices, the graph on `K ∪ {w}` has a
flexible order with smallest vertex `w`. -/
theorem leafOrder : LeafOrderStatement.{u} := by
  intro V _ G K w c n ih hK h2 hn htri hw hc hwc hleaf
  have hK' : Conn G K := conn_iff.2 hK
  have hins : Conn G (insert w K) := hK'.insert hc hwc
  have hcard : (insert w K).card = K.card + 1 := Finset.card_insert_of_notMem hw
  have hwm := Finset.mem_insert_self w K
  by_cases h4 : 4 ≤ K.card
  · obtain ⟨y, hy, hyc⟩ := Finset.exists_mem_ne (by omega : 1 < K.card) c
    exact hasOrder_of_rootBelow ih hins (by omega) (by omega) hwm
      (by rwa [Finset.erase_insert hw])
      ⟨y, Finset.mem_insert_of_mem hy, fun e => hw (e ▸ hy), fun h => hyc (hleaf y hy h)⟩
  · obtain ⟨s, hs, hsl⟩ := exists_leaf_of_card_le_three hK' h2 (by omega) htri hw hc hwc hleaf
    refine hasFlexibleOrderFrom_small hins (by omega) hwm (Finset.mem_insert_of_mem hs)
      (fun e => hw (e ▸ hs)) ⟨c, Finset.mem_insert_of_mem hc, fun v hv => ⟨fun h => ?_, ?_⟩⟩ hsl
    · rcases Finset.mem_insert.1 hv with rfl | hv
      · exact absurd h (G.loopless.irrefl _)
      · exact hleaf v hv h
    · rintro rfl; exact hwc

end Eppdc.Cuts
