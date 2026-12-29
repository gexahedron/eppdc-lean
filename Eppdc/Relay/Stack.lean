module

public import Eppdc.Relay.Compose

/-!
# Composition of relays and stacking

* `Relayed.union`: Lemma `cuts:compose` (Composition of relays).
* `DblOne.stack`: Lemma `cuts:stack` (Stacking).
-/

@[expose] public section

namespace Eppdc.Relay

open Eppdc SimpleGraph PerfMatching Joining Branch

universe u

variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {r : V → ℤ} {v x t : V}
  {K K₁ K₂ Q : Finset V}

theorem two_add_two {A B C : Prop} [Decidable A] [Decidable B] [Decidable C] (h : C ↔ A ∨ B)
    (h' : ¬ (A ∧ B)) : (if A then 2 else 0) + (if B then 2 else 0) = if C then 2 else 0 := by
  by_cases hA : A <;> by_cases hB : B <;> simp_all

theorem lc_single (v y : V) : lc [v] y = if y = v then 1 else 0 := by
  simp [lc, eq_comm]

section Edges

omit [DecidableEq V] in
theorem edge_cases {A B : V → Prop} {a b : V} (h1 : G.Adj a b)
    (h4 : ¬ ((a = v ∧ b = x) ∨ (a = x ∧ b = v))) (ha : A a) (hb : A b) (ha' : B a) (hb' : B b)
    (h : ∀ c, A c → B c → c = x ∨ c = v) : False := by
  rcases h a ha ha' with rfl | rfl <;> rcases h b hb hb' with rfl | rfl
  · exact h1.ne rfl
  · exact h4 (Or.inr ⟨rfl, rfl⟩)
  · exact h4 (Or.inl ⟨rfl, rfl⟩)
  · exact h1.ne rfl

theorem union_edges₁ (hno : ∀ a ∈ K₁, ∀ b ∈ K₂, ¬ G.Adj a b) (a b : V) :
    (G.Adj a b ∧ a ∈ insert x (insert v (K₁ ∪ K₂)) ∧ b ∈ insert x (insert v (K₁ ∪ K₂)) ∧
      ¬ ((a = v ∧ b = x) ∨ (a = x ∧ b = v))) ↔
    (G.Adj a b ∧ a ∈ insert x (insert v K₁) ∧ b ∈ insert x (insert v K₁) ∧
      ¬ ((a = v ∧ b = x) ∨ (a = x ∧ b = v))) ∨
    (G.Adj a b ∧ a ∈ insert x (insert v K₂) ∧ b ∈ insert x (insert v K₂) ∧
      ¬ ((a = v ∧ b = x) ∨ (a = x ∧ b = v))) := by
  simp only [Finset.mem_insert, Finset.mem_union]
  have h1 := hno a
  have h2 := hno b
  constructor
  · rintro ⟨h, ha, hb, h4⟩
    by_cases ha1 : a ∈ K₁
    · have hb1 : b ∉ K₂ := fun hb => h1 ha1 b hb h
      left; exact ⟨h, Or.inr (Or.inr ha1), by clear h1 h2 h4; tauto, h4⟩
    by_cases hb1 : b ∈ K₁
    · have ha2 : a ∉ K₂ := fun ha => h2 hb1 a ha h.symm
      left; exact ⟨h, by clear h1 h2 h4; tauto, Or.inr (Or.inr hb1), h4⟩
    · right; exact ⟨h, by clear h1 h2 h4; tauto, by clear h1 h2 h4; tauto, h4⟩
  · rintro (⟨h, ha, hb, h4⟩ | ⟨h, ha, hb, h4⟩)
    · exact ⟨h, by clear h1 h2 h4; tauto, by clear h1 h2 h4; tauto, h4⟩
    · exact ⟨h, by clear h1 h2 h4; tauto, by clear h1 h2 h4; tauto, h4⟩

theorem union_edges₂ (hd : ∀ u ∈ K₂, u ∉ K₁) (a b : V) :
    ¬ ((G.Adj a b ∧ a ∈ insert x (insert v K₁) ∧ b ∈ insert x (insert v K₁) ∧
      ¬ ((a = v ∧ b = x) ∨ (a = x ∧ b = v))) ∧
    (G.Adj a b ∧ a ∈ insert x (insert v K₂) ∧ b ∈ insert x (insert v K₂) ∧
      ¬ ((a = v ∧ b = x) ∨ (a = x ∧ b = v)))) := by
  rintro ⟨⟨h1, h2, h3, h4⟩, -, h5, h6, -⟩
  refine edge_cases h1 h4 h2 h3 h5 h6 fun c h h' => ?_
  rw [Finset.mem_insert, Finset.mem_insert] at h h'
  have := hd c
  tauto

theorem stack_edges₁ (hxQ : x ∈ Q) (k1 : ∀ a ∈ K, a ≠ v) (k2 : ∀ a ∈ K, a ≠ x)
    (hno : ∀ a ∈ K, ∀ b ∈ Q, G.Adj a b → b = x) (a b : V) :
    (G.Adj a b ∧ a ∈ insert v (K ∪ Q) ∧ b ∈ insert v (K ∪ Q)) ↔
    (G.Adj a b ∧ a ∈ insert x (insert v K) ∧ b ∈ insert x (insert v K) ∧
      ¬ ((a = v ∧ b = x) ∨ (a = x ∧ b = v))) ∨
    (G.Adj a b ∧ a ∈ insert v Q ∧ b ∈ insert v Q) := by
  simp only [Finset.mem_insert, Finset.mem_union]
  constructor
  · rintro ⟨h1, h2, h3⟩
    by_cases ha : a ∈ K
    · refine Or.inl ⟨h1, Or.inr (Or.inr ha), ?_, ?_⟩
      · rcases h3 with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
        · exact Or.inl (hno a ha b h h1)
      · rintro (⟨h, -⟩ | ⟨h, -⟩)
        · exact k1 a ha h
        · exact k2 a ha h
    by_cases hb : b ∈ K
    · refine Or.inl ⟨h1, ?_, Or.inr (Or.inr hb), ?_⟩
      · rcases h2 with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
        · exact Or.inl (hno b hb a h h1.symm)
      · rintro (⟨-, h⟩ | ⟨-, h⟩)
        · exact k2 b hb h
        · exact k1 b hb h
    · right
      exact ⟨h1, h2.imp id fun h => h.resolve_left ha, h3.imp id fun h => h.resolve_left hb⟩
  · have hm : ∀ {a}, a = x ∨ a = v ∨ a ∈ K → a = v ∨ a ∈ K ∨ a ∈ Q := by
      rintro a (rfl | h | h)
      · exact Or.inr (Or.inr hxQ)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩)
    · exact ⟨h1, hm h2, hm h3⟩
    · exact ⟨h1, h2.imp id Or.inr, h3.imp id Or.inr⟩

theorem stack_edges₂ (hd : ∀ u ∈ Q, u ∉ K) (a b : V) :
    ¬ ((G.Adj a b ∧ a ∈ insert x (insert v K) ∧ b ∈ insert x (insert v K) ∧
      ¬ ((a = v ∧ b = x) ∨ (a = x ∧ b = v))) ∧
    (G.Adj a b ∧ a ∈ insert v Q ∧ b ∈ insert v Q)) := by
  rintro ⟨⟨h1, h2, h3, h4⟩, -, h5, h6⟩
  refine edge_cases h1 h4 h2 h3 h5 h6 fun c h h' => ?_
  rw [Finset.mem_insert] at h h'
  rw [Finset.mem_insert] at h
  have := hd c
  tauto

end Edges

/-- **Lemma `cuts:compose` (Composition of relays).**  Let `K₁` and `K₂` be disjoint relayed ordered
graphs with respect to the same vertices `v, x`, without edges between `K₁` and `K₂`.  Then the order
`K₁, K₂` is relayed. -/
theorem Relayed.union (h₁ : Relayed G r v x K₁) (h₂ : Relayed G r v x K₂)
    (hlt : ∀ a ∈ K₁, ∀ b ∈ K₂, r a < r b) (hno : ∀ a ∈ K₁, ∀ b ∈ K₂, ¬ G.Adj a b)
    (hv : v ∉ K₁ ∪ K₂) (hx : x ∉ insert v (K₁ ∪ K₂)) : Relayed G r v x (K₁ ∪ K₂) := by
  classical
  obtain ⟨t₁, T₁, h₁⟩ := h₁
  obtain ⟨t₂, T₂, h₂⟩ := h₂
  have i1 : ∀ {u}, u ∈ K₁ → u ∈ K₁ ∪ K₂ := fun h => Finset.mem_union_left _ h
  have i2 : ∀ {u}, u ∈ K₂ → u ∈ K₁ ∪ K₂ := fun h => Finset.mem_union_right _ h
  have hd : ∀ {u}, u ∈ K₂ → u ∉ K₁ := fun h h' => lt_irrefl _ (hlt _ h' _ h)
  have hv1 : v ∉ K₁ := fun h => hv (i1 h)
  have hv2 : v ∉ K₂ := fun h => hv (i2 h)
  have hxv : x ≠ v := fun h => hx (h ▸ Finset.mem_insert_self _ _)
  have hxK : x ∉ K₁ ∪ K₂ := fun h => hx (Finset.mem_insert_of_mem h)
  have hx1 : x ∉ insert v K₁ := by rw [Finset.mem_insert]; exact fun h => h.elim hxv fun h => hxK (i1 h)
  have hx2 : x ∉ insert v K₂ := by rw [Finset.mem_insert]; exact fun h => h.elim hxv fun h => hxK (i2 h)
  have hxK1 : x ∉ K₁ := fun h => hxK (i1 h)
  have hxK2 : x ∉ K₂ := fun h => hxK (i2 h)
  refine ⟨t₂, ⟨i2 T₂.mem, T₂.adj, fun y hy hxy => ?_⟩, fun M => ?_⟩
  · rcases Finset.mem_union.1 hy with hy | hy
    · exact (hlt y hy _ T₂.mem).le
    · exact T₂.le y hy hxy
  have := nonempty_perfMatching_relayPort hx2 T₂.mem
  have ht1 : ((t₂, true) : Start V) ∉ st K₁ := fun h => hd T₂.mem (mem_st.1 h)
  have hidx : ∀ s, s ∈ relayIndex v x (K₁ ∪ K₂) ↔ s ∈ st K₁ ∪ relayIndex v x K₂ := by
    intro s
    simp only [relayIndex, Finset.mem_insert, Finset.mem_union, mem_st]; tauto
  have hport : relayPort v x (K₁ ∪ K₂) t₂ = st K₁ ∪ relayPort v x K₂ t₂ := by
    ext s
    simp only [relayPort, Finset.mem_erase, hidx, Finset.mem_union]
    constructor
    · rintro ⟨h1, h2 | h2⟩
      · exact Or.inl h2
      · exact Or.inr ⟨h1, h2⟩
    · rintro (h | h)
      · exact ⟨fun e => ht1 (e ▸ h), Or.inl h⟩
      · exact ⟨h.1, Or.inr h.2⟩
  have hSK : ∀ s ∈ relayIndex v x K₂, s.1 ∉ K₁ := by
    intro s hs
    rcases Finset.mem_insert.1 hs with rfl | hs
    · exact hxK1
    rcases Finset.mem_insert.1 (mem_st.1 hs) with e | hs
    · rw [e]; exact hv1
    · exact hd hs
  have hpi : ∀ s ∈ relayPort v x K₂ t₂, s ∈ relayIndex v x K₂ := fun s hs => Finset.mem_of_mem_erase hs
  have hg : ((x, false) : Start V) ∈ relayPort v x K₂ t₂ := Finset.mem_erase.2
    ⟨(startNe (memNe T₂.mem hxK2) _ _).symm, Finset.mem_insert_self _ _⟩
  obtain ⟨Λ, hΛ, σ, hσ, Φ, γ, δ, U, U', H, hγ, hδ, hU, hU', hdis, hc⟩ := exists_stack
    (R := fun y => y ∈ K₂) (g := (x, false)) hv1 hx1 T₁.mem h₁ (P := relayPort v x (K₁ ∪ K₂) t₂)
    (S := relayPort v x K₂ t₂)
    (fun s => by rw [hport, Finset.mem_union, mem_st]) (fun s hs => hSK s (hpi s hs)) hg
    (𝒯 := {σ | IsRelay G r v x K₂ t₂ σ}) (fun σ hσ => hσ.paired) (fun σ hσ => by
      have h1 := hσ.term v
      rw [ite_eq_left (Finset.mem_insert_self _ _)] at h1
      by_contra hn
      push Not at hn
      rw [Finset.sum_eq_zero fun s hs => by rw [lc, ite_eq_right (hn s hs)]] at h1
      omega) (fun σ hσ => ⟨hσ.phi, hσ.phi.mem_self, fun e => (hσ.phi.last e).elim hxv.symm hv2⟩)
    h₂ M
  have hσ : IsRelay G r v x K₂ t₂ σ := hσ
  -- the arms of the upper relay that end at `v`
  have hpos : ∀ u ∈ K₂, ∀ s : Start V, (σ s).getLast? = some v → (u, true) ≠ s := by
    rintro u hu _ h rfl
    rcases (hσ.pos u hu).last h with e | e | e
    · exact hv2 (e ▸ hu)
    · exact hxv e.symm
    · exact hv2 e.1
  have hup : ∀ u ∈ K₂, Φ (u, true) = σ (u, true) := fun u hu =>
    H.up (u, true) (hd hu) (startNe (memNe hu hxK2) _ _) (hpos u hu γ H.lastγ) (hpos u hu δ H.lastδ)
  -- the prolongation by the paths of the lower relay that start at `v`
  have hext : ∀ {P : V → Prop} {o : V} (b : Bool) {w : List V}, w.getLast? = some v → Arm G P o w →
      (∀ u ∈ w, u ∉ K₁) → (∀ u ∈ K₁, P u) → Arm G P o (app w (Λ (v, b))) :=
    fun b w hw h h1 h2 => h.app hw (hΛ.dep b) (fun u hu hu' => h1 u hu' ((hΛ.dep b).2.2.2 u hu))
      fun u hu => h2 u ((hΛ.dep b).2.2.2 u hu)
  have hU1 : ∀ u ∈ U', u = x ∨ u ∈ K₂ := fun u hu => hU'.mem hu
  refine ⟨Φ, ⟨fun u hu => ?_, fun u hu => ?_, fun b => ?_, ?_, ?_, fun a b => ?_, fun y => ?_⟩, hc⟩
  · rcases Finset.mem_union.1 hu with hu | hu
    · have hA := (hΛ.pos u hu).imp (Q := fun y => y = x ∨ (y ∈ K₁ ∪ K₂ ∧ r u < r y)) fun y hy =>
        hy.imp id fun hy => ⟨i1 hy.1, hy.2⟩
      by_cases h : u = t₁
      · subst h
        rw [H.at_t]
        refine hA.app hΛ.tau hU' (fun z hz hz' => ?_) fun z hz => Or.inr ⟨i2 (hU'.2.2.2 z hz), ?_⟩
        · have h1 := hU'.2.2.2 z hz
          rcases (hΛ.pos u hu).mem hz' with e | e | e
          · exact hd h1 (e ▸ hu)
          · exact hxK2 (e ▸ h1)
          · exact hd h1 e.1
        · exact hlt u hu z (hU'.2.2.2 z hz)
      · rw [H.low (u, true) hu (startNe h _ _)]; exact hA
    · rw [hup u hu]
      exact (hσ.pos u hu).imp fun y hy => hy.imp id fun hy => ⟨i2 hy.1, hy.2⟩
  · rcases Finset.mem_union.1 hu with hu | hu
    · rw [H.low (u, false) hu (by simp)]
      exact (hΛ.neg u hu).imp fun y hy => hy.imp id fun hy => ⟨i1 hy.1, hy.2⟩
    · have hA := (hσ.neg u hu).imp (Q := fun y => y = v ∨ (y ∈ K₁ ∪ K₂ ∧ r y < r u)) fun y hy =>
        hy.imp id fun hy => ⟨i2 hy.1, hy.2⟩
      have h1 : ∀ z ∈ σ (u, false), z ∉ K₁ := fun z hz => by
        rcases (hσ.neg u hu).mem hz with e | e | e
        · rw [e]; exact hd hu
        · rw [e]; exact hv1
        · exact hd e.1
      have h2 : ∀ z ∈ K₁, z = v ∨ (z ∈ K₁ ∪ K₂ ∧ r z < r u) := fun z hz =>
        Or.inr ⟨i1 hz, hlt z hz u hu⟩
      by_cases h3 : (u, false) = γ
      · rw [h3, H.at_γ, ← h3]
        exact hext true (by rw [h3]; exact H.lastγ) hA h1 h2
      by_cases h4 : (u, false) = δ
      · rw [h4, H.at_δ, ← h4]
        exact hext false (by rw [h4]; exact H.lastδ) hA h1 h2
      · rw [H.up (u, false) (hd hu) (startNe (memNe hu hxK2) _ _) h3 h4]; exact hA
  · have hA := (hσ.dep b).imp (Q := fun y => y ∈ K₁ ∪ K₂) fun y hy => i2 hy
    have h1 : ∀ z ∈ σ (v, b), z ∉ K₁ := fun z hz => by
      rcases (hσ.dep b).mem hz with e | e
      · rw [e]; exact hv1
      · exact hd e
    by_cases h3 : (v, b) = γ
    · rw [h3, H.at_γ, ← h3]
      exact hext true (by rw [h3]; exact H.lastγ) hA h1 fun z => i1
    by_cases h4 : (v, b) = δ
    · rw [h4, H.at_δ, ← h4]
      exact hext false (by rw [h4]; exact H.lastδ) hA h1 fun z => i1
    · rw [H.up (v, b) hv1 (startNe hxv.symm _ _) h3 h4]; exact hA
  · rw [H.at_g]
    refine (hU.imp fun y hy => i2 hy).app H.lastU hΛ.phi (fun z hz hz' => ?_) fun z hz =>
      i1 (hΛ.phi.2.2.2 z hz)
    have h1 := hΛ.phi.2.2.2 z hz
    rcases hU.mem hz' with e | e
    · exact hxK1 (by rw [← show z = x from e]; exact h1)
    · exact hd e h1
  · rw [hup t₂ T₂.mem]; exact hσ.tau
  · have e : relayIndex v x (K₁ ∪ K₂) = st K₁ ∪ relayIndex v x K₂ := Finset.ext hidx
    rw [e, H.edge hΛ T₁.mem hv1 hx1 hSK (hpi _ hg) (hpi _ hγ) (hpi _ hδ), hΛ.edge, hσ.edge]
    exact two_add_two (union_edges₁ hno a b) (union_edges₂ (fun _ => hd) a b)
  · have h1 := H.term hΛ T₁.mem hv1 hx1 (fun s hs => hSK s (hpi s hs)) hg hγ hδ y
    rw [hΛ.term, hσ.term, lc_single] at h1
    rw [hport]
    by_cases hy : y = v
    · subst hy
      simp only [Finset.mem_insert_self, ite_true] at h1 ⊢
      omega
    · simp only [Finset.mem_insert, Finset.mem_union, hy, false_or, ite_false] at h1 ⊢
      by_cases hy1 : y ∈ K₁
      · have hy2 : y ∉ K₂ := fun h => hd h hy1
        simp only [hy1, hy2, ite_true, ite_false, true_or] at h1 ⊢
        omega
      · simp only [hy1, ite_false, false_or] at h1 ⊢
        omega

/-- **Lemma `cuts:stack` (Stacking).**  Let `v, Q` be a strongly double order with one mark at `x ∈ Q`.
Let `K` be a relayed ordered graph below `Q`, and suppose that `x` is the only vertex of `Q` with
neighbours in `K`.  Then the order `v, K, Q` is strongly double with one mark. -/
theorem DblOne.stack (h : DblOne G r v x Q) (hxQ : x ∈ Q) (hK : Relayed G r v x K)
    (hlt : ∀ a ∈ K, ∀ b ∈ Q, r a < r b) (hno : ∀ a ∈ K, ∀ b ∈ Q, G.Adj a b → b = x)
    (hvK : v ∉ K) (hvQ : v ∉ Q) : DblOne G r v x (K ∪ Q) := by
  classical
  obtain ⟨t, T, hK⟩ := hK
  have i1 : ∀ {u}, u ∈ K → u ∈ K ∪ Q := fun h => Finset.mem_union_left _ h
  have i2 : ∀ {u}, u ∈ Q → u ∈ K ∪ Q := fun h => Finset.mem_union_right _ h
  have hd : ∀ {u}, u ∈ Q → u ∉ K := fun h h' => lt_irrefl _ (hlt _ h' _ h)
  have hxv : x ≠ v := memNe hxQ hvQ
  have hx1 : x ∉ insert v K := by
    rw [Finset.mem_insert]; exact fun h => h.elim hxv (hd hxQ)
  intro M
  have hst : st (insert v (K ∪ Q)) = st K ∪ st (insert v Q) := by
    ext s
    simp only [Finset.mem_union, mem_st, Finset.mem_insert]; tauto
  have hSK : ∀ s ∈ st (insert v Q), s.1 ∉ K := by
    intro s hs
    rcases Finset.mem_insert.1 (mem_st.1 hs) with e | hs
    · rw [e]; exact hvK
    · exact hd hs
  have hg : ((v, true) : Start V) ∈ st (insert v Q) := mem_st.2 (Finset.mem_insert_self _ _)
  obtain ⟨Λ, hΛ, σ, ⟨hσ, hσn, -⟩, Φ, γ, δ, U, U', H, hγ, hδ, hU, hU', hdis, hc⟩ := exists_stack
    (R := fun y => y ∈ Q) (g := (v, true)) hvK hx1 T.mem hK (P := st (insert v (K ∪ Q)))
    (S := st (insert v Q))
    (fun s => by rw [hst, Finset.mem_union, mem_st]) hSK hg
    (𝒯 := {σ | IsTwo G r v Q σ ∧ Nontriv v σ ∧ x ∈ σ (v, true)}) (fun σ hσ => hσ.1.paired)
    (fun σ hσ => by
      have h1 := hσ.1.term v
      rw [ite_eq_left (Finset.mem_insert_self _ _)] at h1
      by_contra hn
      push Not at hn
      rw [Finset.sum_eq_zero fun s hs => by rw [lc, ite_eq_right (hn s hs)]] at h1
      omega) (fun σ hσ => ⟨hσ.1.dep true, hσ.2.2, hσ.2.1 true⟩)
    (fun M => by obtain ⟨σ, h1, h2, h3⟩ := h M; exact ⟨σ, ⟨h1, h2⟩, h3⟩) M
  have hpos : ∀ u ∈ Q, ∀ s : Start V, (σ s).getLast? = some v → (u, true) ≠ s := by
    rintro u hu _ h rfl
    rcases (hσ.pos u hu).last h with e | e
    · exact hvQ (e ▸ hu)
    · exact hvQ e.1
  have hvf : ∀ s : Start V, (σ s).getLast? = some v → (v, false) ≠ s := by
    rintro _ h rfl
    exact hσn false h
  have hΦv : Φ (v, false) = σ (v, false) :=
    H.up (v, false) hvK (by simp) (hvf γ H.lastγ) (hvf δ H.lastδ)
  have hext : ∀ {P : V → Prop} {o : V} (b : Bool) {w : List V}, w.getLast? = some v → Arm G P o w →
      (∀ u ∈ w, u ∉ K) → (∀ u ∈ K, P u) → Arm G P o (app w (Λ (v, b))) :=
    fun b w hw h h1 h2 => h.app hw (hΛ.dep b) (fun u hu hu' => h1 u hu' ((hΛ.dep b).2.2.2 u hu))
      fun u hu => h2 u ((hΛ.dep b).2.2.2 u hu)
  refine ⟨Φ, ⟨fun u hu => ?_, fun u hu => ?_, fun b => ?_, fun a b => ?_, fun y => ?_⟩, ⟨?_, ?_⟩, hc⟩
  · rcases Finset.mem_union.1 hu with hu | hu
    · have hA := (hΛ.pos u hu).imp (Q := fun y => y ∈ K ∪ Q ∧ r u < r y) fun y hy => by
        rcases hy with rfl | hy
        · exact ⟨i2 hxQ, hlt u hu y hxQ⟩
        · exact ⟨i1 hy.1, hy.2⟩
      by_cases h : u = t
      · subst h
        rw [H.at_t]
        refine hA.app hΛ.tau hU' (fun z hz hz' => ?_) fun z hz =>
          ⟨i2 (hU'.2.2.2 z hz), hlt u hu z (hU'.2.2.2 z hz)⟩
        have h1 := hU'.2.2.2 z hz
        rcases (hΛ.pos u hu).mem hz' with e | e | e
        · exact hd h1 (e ▸ hu)
        · have h2 := hU'.2.2.1
          rw [hU'.eq_cons] at h2
          exact (List.nodup_cons.1 h2).1 (e ▸ hz)
        · exact hd h1 e.1
      · rw [H.low (u, true) hu (startNe h _ _)]; exact hA
    · rw [H.up (u, true) (hd hu) (startNe (memNe hu hvQ) _ _) (hpos u hu γ H.lastγ)
        (hpos u hu δ H.lastδ)]
      exact (hσ.pos u hu).imp fun y hy => ⟨i2 hy.1, hy.2⟩
  · rcases Finset.mem_union.1 hu with hu | hu
    · rw [H.low (u, false) hu (by simp)]
      exact (hΛ.neg u hu).imp fun y hy => hy.imp id fun hy => ⟨i1 hy.1, hy.2⟩
    · have hA := (hσ.neg u hu).imp (Q := fun y => y = v ∨ (y ∈ K ∪ Q ∧ r y < r u)) fun y hy =>
        hy.imp id fun hy => ⟨i2 hy.1, hy.2⟩
      have h1 : ∀ z ∈ σ (u, false), z ∉ K := fun z hz => by
        rcases (hσ.neg u hu).mem hz with e | e | e
        · rw [e]; exact hd hu
        · rw [e]; exact hvK
        · exact hd e.1
      have h2 : ∀ z ∈ K, z = v ∨ (z ∈ K ∪ Q ∧ r z < r u) := fun z hz =>
        Or.inr ⟨i1 hz, hlt z hz u hu⟩
      by_cases h3 : (u, false) = γ
      · rw [h3, H.at_γ, ← h3]
        exact hext true (by rw [h3]; exact H.lastγ) hA h1 h2
      by_cases h4 : (u, false) = δ
      · rw [h4, H.at_δ, ← h4]
        exact hext false (by rw [h4]; exact H.lastδ) hA h1 h2
      · rw [H.up (u, false) (hd hu) (by simp) h3 h4]; exact hA
  · cases b
    · rw [hΦv]; exact (hσ.dep false).imp fun y => i2
    · rw [H.at_g]
      refine (hU.imp fun y hy => i2 hy).app H.lastU hΛ.phi (fun z hz hz' => ?_) fun z hz =>
        i1 (hΛ.phi.2.2.2 z hz)
      have h1 := hΛ.phi.2.2.2 z hz
      rcases hU.mem hz' with e | e
      · exact hvK (by rw [← show z = v from e]; exact h1)
      · exact hd e h1
  · rw [hst, H.edge hΛ T.mem hvK hx1 hSK hg hγ hδ, hΛ.edge, hσ.edge]
    exact two_add_two (stack_edges₁ hxQ (fun _ h => memNe h hvK) (fun _ h => memNe h (hd hxQ)) hno a b)
      (stack_edges₂ (fun _ => hd) a b)
  · have h1 := H.term hΛ T.mem hvK hx1 hSK hg hγ hδ y
    rw [hΛ.term, hσ.term, lc_single] at h1
    rw [hst]
    by_cases hy : y = v
    · subst hy
      simp only [Finset.mem_insert_self, ite_true] at h1 ⊢
      omega
    · simp only [Finset.mem_insert, Finset.mem_union, hy, false_or, ite_false] at h1 ⊢
      by_cases hy1 : y ∈ K
      · have hy2 : y ∉ Q := fun h => hd h hy1
        simp only [hy1, hy2, ite_true, ite_false, true_or] at h1 ⊢
        omega
      · simp only [hy1, ite_false, false_or] at h1 ⊢
        omega
  · intro b
    cases b
    · rw [hΦv]; exact hσn false
    · rw [H.last_g hΛ]
      exact fun e => (hΛ.phi.last e).elim hxv.symm hvK
  · rw [H.at_g]
    exact List.mem_append_left _ (List.mem_of_getLast? H.lastU)

end Eppdc.Relay
