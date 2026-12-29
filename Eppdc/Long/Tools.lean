module

public import Eppdc.CutsStatements
public import Eppdc.TwoConn
public import Eppdc.Branch
public import Eppdc.Compute.Four

/-!
# Tools for Section 11

* `isoOfInj`: an ordered graph whose vertices in increasing order are `φ 0, φ 1, …` is isomorphic to
  a graph on `Fin n` in the natural order.
* `card_edge_swap`, `card_last_swap`: exchanging the final parts of two words after a common vertex
  does not change the number of words through an edge or with a given last vertex.
* `PathSys`: families of paths in which every edge is used twice and every vertex is twice a last
  vertex, without a sign condition.
* `join_edge`, `join_cross`, `join_term`: the family `Λ` of the proof of `lem:greatest`, where the
  family on the lower part is only required to be a `PathSys`.
* `reach_of_swap_last`: exchanging the last vertices of two members of a family (`lem:exchange`).
-/

@[expose] public section

namespace Eppdc.Long

open SimpleGraph Joining PerfMatching

universe u

variable {V : Type u}

/-- An ordered graph whose vertices in increasing order are `φ 0, φ 1, …` is isomorphic to a graph
on `Fin n` in the natural order. -/
noncomputable def isoOfInj {n : ℕ} [NeZero n] {K : SimpleGraph (Fin n)} {D : OGraph V}
    {φ : Fin n → V} (hφ : Function.Injective φ) (hv : ∀ u, u ∈ D.verts ↔ ∃ i, φ i = u)
    (hadj : ∀ i j, D.graph.Adj (φ i) (φ j) ↔ K.Adj i j)
    (hlt : ∀ i j, i < j → D.rank (φ i) < D.rank (φ j)) :
    Compute.OGraph.Iso (natOrder K) D where
  fwd := φ
  inv := Function.invFun φ
  to_mem i _ := (hv _).2 ⟨i, rfl⟩
  inv_mem _ _ := Finset.mem_univ _
  inv_to i _ := Function.leftInverse_invFun hφ i
  to_inv u hu := by
    obtain ⟨i, rfl⟩ := (hv u).1 hu
    rw [Function.leftInverse_invFun hφ i]
  adj_to i j h := (hadj i j).2 h
  adj_inv a b h := by
    obtain ⟨h1, h2⟩ := D.adj_mem h
    obtain ⟨i, rfl⟩ := (hv _).1 h1
    obtain ⟨j, rfl⟩ := (hv _).1 h2
    rw [Function.leftInverse_invFun hφ i, Function.leftInverse_invFun hφ j]
    exact (hadj i j).1 h
  lt_iff i _ j _ := by
    change (i.1 : ℤ) < (j.1 : ℤ) ↔ _
    rcases lt_trichotomy i j with h | h | h
    · exact iff_of_true (by exact_mod_cast h) (hlt i j h)
    · subst h; simp
    · refine iff_of_false (fun h' => ?_) (hlt j i h).not_gt
      have : j.1 < i.1 := h
      omega

section Words

variable {A B B' C : List V} {v a b : V}

/-- The edges of a word without repetition that is cut at the letter `v`. -/
theorem edge_ind [DecidableEq V] (hn : (A ++ v :: B).Nodup) (hab : a ≠ b) :
    (if UsesEdge (A ++ v :: B) a b then 1 else 0 : ℕ) =
      (if UsesEdge (A ++ [v]) a b then 1 else 0) + if UsesEdge (v :: B) a b then 1 else 0 := by
  have hdis : ¬ (UsesEdge (A ++ [v]) a b ∧ UsesEdge (v :: B) a b) := by
    rintro ⟨h1, h2⟩
    have key : ∀ x, x ∈ A ++ [v] → x ∈ v :: B → x = v := by
      intro x h3 h4
      rcases List.mem_append.1 h3 with h3 | h3
      · exact absurd rfl ((List.nodup_append.1 hn).2.2 x h3 x h4)
      · simpa using h3
    exact hab ((key a h1.mem.1 h2.mem.1).trans (key b h1.mem.2 h2.mem.2).symm)
  have h := usesEdge_append_cons (l := A) (b := v) (q := B) (u := a) (v := b)
  by_cases h1 : UsesEdge (A ++ [v]) a b <;> by_cases h2 : UsesEdge (v :: B) a b <;>
    simp_all

theorem getLast?_cut : (A ++ v :: B).getLast? = (v :: B).getLast? := by
  rw [List.getLast?_append_of_ne_nil _ (by simp)]

variable [DecidableEq V] {S : Finset (Start V)} {s₁ s₂ : Start V} {σ σ' : Start V → List V}

theorem card_swap (h₁ : s₁ ∈ S) (h₂ : s₂ ∈ S) (hne : s₁ ≠ s₂) {p p' : Start V → Prop}
    [DecidablePred p] [DecidablePred p'] (h : ∀ s ∈ S, s ≠ s₁ → s ≠ s₂ → (p' s ↔ p s))
    (h' : ((if p' s₁ then 1 else 0) + (if p' s₂ then 1 else 0) : ℕ) =
      (if p s₁ then 1 else 0) + if p s₂ then 1 else 0) :
    (S.filter p').card = (S.filter p).card := by
  have h2 : s₂ ∈ S.erase s₁ := Finset.mem_erase.2 ⟨hne.symm, h₂⟩
  rw [Finset.card_filter, Finset.card_filter, ← Finset.add_sum_erase S _ h₁,
    ← Finset.add_sum_erase _ _ h2, ← Finset.add_sum_erase S _ h₁, ← Finset.add_sum_erase _ _ h2,
    ← add_assoc, ← add_assoc, h']
  congr 1
  refine Finset.sum_congr rfl fun s hs => ?_
  simp only [Finset.mem_erase] at hs
  simp only [h s hs.2.2 hs.2.1 hs.1]

/-- `σ'` arises from `σ` by exchanging the final parts of the words at `s₁` and `s₂` after the
common vertex `v`. -/
structure TailSwap (σ σ' : Start V → List V) (s₁ s₂ : Start V) (A B C B' : List V) (v : V) :
    Prop where
  ne : s₁ ≠ s₂
  e₁ : σ s₁ = A ++ v :: B
  e₂ : σ s₂ = C ++ v :: B'
  e₁' : σ' s₁ = A ++ v :: B'
  e₂' : σ' s₂ = C ++ v :: B
  other : ∀ s, s ≠ s₁ → s ≠ s₂ → σ' s = σ s

/-- The number of words through an edge does not change. -/
theorem card_edge_swap (H : TailSwap σ σ' s₁ s₂ A B C B' v) (h₁ : s₁ ∈ S) (h₂ : s₂ ∈ S)
    (n₁ : (σ s₁).Nodup) (n₂ : (σ s₂).Nodup) (n₁' : (σ' s₁).Nodup) (n₂' : (σ' s₂).Nodup)
    (hab : a ≠ b) :
    (S.filter fun s => UsesEdge (σ' s) a b).card = (S.filter fun s => UsesEdge (σ s) a b).card := by
  refine card_swap h₁ h₂ H.ne (fun s _ h h' => by rw [H.other s h h']) ?_
  rw [H.e₁] at n₁ ⊢
  rw [H.e₂] at n₂ ⊢
  rw [H.e₁'] at n₁' ⊢
  rw [H.e₂'] at n₂' ⊢
  rw [edge_ind n₁ hab, edge_ind n₂ hab, edge_ind n₁' hab, edge_ind n₂' hab]
  omega

/-- The number of words with a given last vertex does not change. -/
theorem card_last_swap (H : TailSwap σ σ' s₁ s₂ A B C B' v) (h₁ : s₁ ∈ S) (h₂ : s₂ ∈ S) (a : V) :
    (S.filter fun s => (σ' s).getLast? = some a).card =
      (S.filter fun s => (σ s).getLast? = some a).card := by
  refine card_swap h₁ h₂ H.ne (fun s _ h h' => by rw [H.other s h h']) ?_
  rw [H.e₁, H.e₂, H.e₁', H.e₂']
  simp only [getLast?_cut]
  omega

end Words

/-! ### Families of paths -/

section PathSys

variable [DecidableEq V] {D : OGraph V} {σ : Start V → List V}

/-- A family of paths of `D`, one for every start, such that every edge lies on exactly two of them
and every vertex is the last vertex of exactly two of them. -/
structure PathSys (D : OGraph V) (σ : Start V → List V) : Prop where
  path : ∀ s : Start V, s.1 ∈ D.verts → IsPathFrom D s.1 (σ s)
  edge_twice : ∀ u v : V, D.graph.Adj u v →
    (D.starts.filter fun s => UsesEdge (σ s) u v).card = 2
  term_twice : ∀ v ∈ D.verts, (D.starts.filter fun s => (σ s).getLast? = some v).card = 2

theorem PathSys.of_relaxed {free : Set (Start V)} (h : IsRelaxedSystem D free σ) : PathSys D σ where
  path s hs := by
    by_cases hf : s ∈ free
    · exact h.path s (OGraph.mem_starts.2 hs) hf
    · have := h.arm s (OGraph.mem_starts.2 hs) hf
      exact ⟨this.1, this.isChain, this.nodup⟩
  edge_twice := h.edge_twice
  term_twice := h.term_twice

theorem PathSys.of_system (h : IsSystem D σ) : PathSys D σ :=
  .of_relaxed (Compute.isRelaxedSystem_empty.2 h)

namespace PathSys

variable (h : PathSys D σ) {s : Start V} (hs : s.1 ∈ D.verts)

include h hs

theorem mem_verts : ∀ u ∈ σ s, u ∈ D.verts :=
  mem_verts_of_isChain (h.path s hs).2.1 fun v hv => by
    rw [(h.path s hs).1] at hv; exact Option.some.inj hv ▸ hs

theorem eq_cons : σ s = s.1 :: (σ s).tail := List.eq_cons_of_mem_head? (h.path s hs).1

theorem adj {u v : V} (hu : UsesEdge (σ s) u v) : D.graph.Adj u v := hu.rel (h.path s hs).2.1

theorem exists_last : ∃ v ∈ D.verts, (σ s).getLast? = some v := by
  have h1 : σ s ≠ [] := by rw [h.eq_cons hs]; simp
  exact ⟨_, h.mem_verts hs _ (List.getLast_mem h1), List.getLast?_eq_some_getLast h1⟩

end PathSys

/-- A family in which every vertex is the last vertex of exactly two members is paired. -/
theorem paired_of_term (h1 : ∀ s ∈ D.starts, ∃ v ∈ D.verts, (σ s).getLast? = some v)
    (h2 : ∀ v ∈ D.verts, (D.starts.filter fun s => (σ s).getLast? = some v).card = 2) :
    Paired fun s : D.Port => (σ s.1).getLast? := by
  intro s
  obtain ⟨v, hv, e⟩ := h1 s.1 (OGraph.mem_starts.2 s.2)
  obtain ⟨a, b, hab, h3⟩ := (card_filter_starts_eq_two D _).1 (h2 v hv)
  rcases (h3 s).1 e with rfl | rfl
  · exact ⟨b, ⟨hab.symm, ((h3 b).2 (Or.inr rfl)).trans e.symm⟩, fun t ht =>
      ((h3 t).1 (ht.2.trans e)).resolve_left ht.1⟩
  · exact ⟨a, ⟨hab, ((h3 a).2 (Or.inl rfl)).trans e.symm⟩, fun t ht =>
      ((h3 t).1 (ht.2.trans e)).resolve_right ht.1⟩

end PathSys

/-! ### The family `Λ` of `lem:greatest` without sign conditions on the lower part -/

section Join

variable [DecidableEq V] {E : OGraph V} {W R : Finset V} {h : V} {σ θ : Start V → List V}
  {q s : Start V} (H : IsGreatestNbr E W R h) (hσ : PathSys (E.sub W H.lower) σ)
  (hθ : IsSystem (E.sub (insert h R) H.upper) θ) (hq : IsLinkStart E R h θ q)

include H hσ hθ hq

/-- Every edge outside `F` lies on exactly two members of `Λ`. -/
theorem join_edge {u v : V} (huv : E.graph.Adj u v) (hF : ¬ (crossGraph E W R h).Adj u v) :
    (E.starts.filter fun s => UsesEdge (joinTail h R q σ θ s) u v).card = 2 := by
  rw [card_starts_filter, ← Nat.card_congr ((linkEquiv H).subtypeEquiv
    (p := fun z => UsesEdge (joinTail h R q σ θ (linkEquiv H z).1) u v) fun _ => Iff.rfl)]
  simp only [joinTail_linkEquiv H hq]
  rw [continueFamily_edge_card (P := fun s : (E.sub (insert h R) H.upper).Port => θ s.1)
    (Q := fun s : (E.sub W H.lower).Port => σ s.1) (u := h) (fun e => hq.ne (congrArg Subtype.val e))
    (upper_arm_h H hθ) (hσ.path (h, true) H.mem).1 hq.last ?_ rfl huv.ne]
  · by_cases hW : u ∈ W ∧ v ∈ W
    · have h1 := hσ.edge_twice u v ⟨huv, hW⟩
      rw [card_starts_filter] at h1
      rw [h1, natCard_subtype_eq_zero]
      intro x hx
      obtain ⟨-, h2, h3⟩ := (hθ.arm x.1 (OGraph.mem_starts.2 x.2)).adj_of_usesEdge hx
      refine huv.ne (Eq.trans (b := h) ?_ (Eq.symm ?_))
      · exact (Finset.mem_insert.1 h2).resolve_right (H.notMem hW.1)
      · exact (Finset.mem_insert.1 h3).resolve_right (H.notMem hW.2)
    · have h1 : u ∈ insert h R ∧ v ∈ insert h R := by
        obtain ⟨hu, hv⟩ := E.adj_mem huv
        rw [crossGraph_adj] at hF
        simp only [Finset.mem_insert]
        have := H.mem
        rcases H.cases hu with hu | hu <;> rcases H.cases hv with hv | hv
        · exact absurd ⟨hu, hv⟩ hW
        · by_cases e : u = h
          · exact ⟨Or.inl e, Or.inr hv⟩
          · exact absurd ⟨huv, Or.inl ⟨hu, e, hv⟩⟩ hF
        · by_cases e : v = h
          · exact ⟨Or.inr hu, Or.inl e⟩
          · exact absurd ⟨huv, Or.inr ⟨hv, e, hu⟩⟩ hF
        · exact ⟨Or.inr hu, Or.inr hv⟩
      have h2 := hθ.edge_twice u v ⟨huv, h1⟩
      rw [card_starts_filter] at h2
      rw [h2, natCard_subtype_eq_zero]
      intro x hx
      exact hW (hσ.adj x.2 hx).2
  · intro x hx hx'
    have h1 := (hθ.arm q (by simpa using hq.mem)).mem_verts (by simpa using hq.mem) x hx
    have h2 := hσ.mem_verts (s := (h, true)) H.mem x hx'
    exact (Finset.mem_insert.1 h1).resolve_right (H.notMem h2)

/-- No edge of `F` lies on a member of `Λ`. -/
theorem join_cross {u v : V} (hF : (crossGraph E W R h).Adj u v) (hs : s ∈ E.starts) :
    ¬ UsesEdge (joinTail h R q σ θ s) u v := by
  have hσ' : ∀ s : Start V, s.1 ∈ W → ¬ UsesEdge (σ s) u v := fun s hs hu => by
    obtain ⟨-, h1, h2⟩ := hσ.adj hs hu
    rcases hF.2 with h3 | h3
    · exact H.notMem h2 h3.2.2
    · exact H.notMem h1 h3.2.2
  have hθ' : ∀ s : Start V, s.1 ∈ insert h R → ¬ UsesEdge (θ s) u v := fun s hs hu => by
    obtain ⟨-, h1, h2⟩ := (hθ.arm s (by simpa using hs)).adj_of_usesEdge hu
    rcases hF.2 with h3 | h3
    · exact H.notMem h3.1 ((Finset.mem_insert.1 h1).resolve_left h3.2.1)
    · exact H.notMem h3.1 ((Finset.mem_insert.1 h2).resolve_left h3.2.1)
  by_cases h1 : s = q
  · subst h1
    rw [joinTail_q, usesEdge_append_of_last hq.last,
      ← List.eq_cons_of_mem_head? (hσ.path (h, true) H.mem).1]
    rintro (h2 | h2)
    · exact hθ' _ hq.mem h2
    · exact hσ' _ H.mem h2
  · by_cases h2 : s.1 ∈ R ∨ s = (h, true)
    · rw [joinTail_upper h1 h2]
      refine hθ' _ ?_
      rcases h2 with h2 | rfl
      · exact Finset.mem_insert_of_mem h2
      · exact Finset.mem_insert_self _ _
    · push Not at h2
      have hW := (H.cases (OGraph.mem_starts.1 hs)).resolve_right h2.1
      rw [joinTail_lower H hq hW h2.2]
      exact hσ' _ hW

/-- Exactly two members of `Λ` end at every vertex. -/
theorem join_term {v : V} (hv : v ∈ E.verts) :
    (E.starts.filter fun s => (joinTail h R q σ θ s).getLast? = some v).card = 2 := by
  rw [card_starts_filter, ← Nat.card_congr ((linkEquiv H).subtypeEquiv
    (p := fun z => (joinTail h R q σ θ (linkEquiv H z).1).getLast? = some v) fun _ => Iff.rfl)]
  simp only [joinTail_linkEquiv H hq]
  have key := continueFamily_last_card
    (P := fun s : (E.sub (insert h R) H.upper).Port => θ s.1)
    (Q := fun s : (E.sub W H.lower).Port => σ s.1)
    (p₁ := ⟨(h, false), Finset.mem_insert_self _ _⟩) (p₂ := ⟨(h, true), H.mem⟩)
    (q₁ := ⟨q, hq.mem⟩) (X := θ q ++ (σ (h, true)).tail)
    (fun e => hq.ne (congrArg Subtype.val e))
    (hq.last.trans (by rw [upper_arm_h H hθ]; rfl)) (by
      rw [getLast?_append_of_last hq.last,
        ← List.eq_cons_of_mem_head? (hσ.path (h, true) H.mem).1]) v
  have c1 : v ∈ insert h R → Nat.card {x : (E.sub (insert h R) H.upper).Port //
      (θ x.1).getLast? = some v} = 2 := fun h' =>
    (card_starts_filter _ fun s => (θ s).getLast? = some v).symm.trans (hθ.term_twice v h')
  have c2 : v ∈ W → Nat.card {x : (E.sub W H.lower).Port // (σ x.1).getLast? = some v} = 2 :=
    fun h' =>
    (card_starts_filter _ fun s => (σ s).getLast? = some v).symm.trans (hσ.term_twice v h')
  have c3 : v ∉ insert h R → Nat.card {x : (E.sub (insert h R) H.upper).Port //
      (θ x.1).getLast? = some v} = 0 := fun h' => natCard_subtype_eq_zero fun x hx =>
    h' ((hθ.arm x.1 (OGraph.mem_starts.2 x.2)).mem_verts x.2 v (List.mem_of_getLast? hx))
  have c4 : v ∉ W → Nat.card {x : (E.sub W H.lower).Port // (σ x.1).getLast? = some v} = 0 :=
    fun h' => natCard_subtype_eq_zero fun x hx =>
    h' (hσ.mem_verts x.2 v (List.mem_of_getLast? hx))
  have c5 : Nat.card {_b : Bool // (θ (h, false)).getLast? = some v} = if v = h then 2 else 0 := by
    rw [upper_arm_h H hθ]
    split_ifs with e
    · subst e; simp
    · exact natCard_subtype_eq_zero fun _ h' => e (by simpa using h'.symm)
  simp only [c5] at key
  by_cases e : v = h
  · subst e
    rw [c1 (Finset.mem_insert_self _ _), c2 H.mem, ite_eq_left rfl] at key
    omega
  · rw [ite_eq_right e] at key
    rcases H.cases hv with hv | hv
    · rw [c2 hv, c3 fun h' => H.notMem hv ((Finset.mem_insert.1 h').resolve_left e)] at key
      omega
    · rw [c1 (Finset.mem_insert_of_mem hv), c4 fun h' => H.notMem h' hv] at key
      omega

end Join

/-! ### Exchanging the last vertices of two members -/

section Exchange

variable {S U : Type*}

/-- One step between two ports: the same last vertex, or a pair of `M`. -/
def Step (t : S → U) (M : PerfMatching S) (a b : S) : Prop := t a = t b ∨ b = M.mate a

/-- Two ports joined by steps. -/
abbrev Joined (t : S → U) (M : PerfMatching S) : S → S → Prop := Relation.ReflTransGen (Step t M)

theorem Joined.symm {t : S → U} {M : PerfMatching S} {a b : S} (h : Joined t M a b) :
    Joined t M b a := by
  induction h with
  | refl => exact .refl
  | tail _ h ih =>
    refine .head ?_ ih
    rcases h with h | h
    · exact Or.inl h.symm
    · exact Or.inr (by rw [h, M.mate_mate])

theorem Joined.last {t : S → U} {M : PerfMatching S} {a b : S} (h : t a = t b) : Joined t M a b :=
  .single (Or.inl h)

theorem Joined.pair {t : S → U} {M : PerfMatching S} {a b : S} (h : M.mate a = b) :
    Joined t M a b := .single (Or.inr h.symm)

theorem joined_iff {t : S → U} (h : Paired t) {M : PerfMatching S} {a b : S} :
    Joined t M a b ↔ AltReach h.matching.mate M.mate a b := by
  constructor
  · intro h1
    induction h1 with
    | refl => exact .refl _
    | tail _ h1 ih =>
      refine ih.trans ?_
      rcases h1 with h1 | h1
      · rcases h.eq_iff.1 h1.symm with rfl | rfl
        · exact .refl _
        · exact .left _ _ _
      · rw [h1]; exact .right _ _ _
  · intro h1
    refine Relation.ReflTransGen.mono (fun x y hxy => ?_) _ _ h1
    rcases hxy with rfl | rfl
    · exact Or.inl (h.apply_mate x).symm
    · exact Or.inr rfl

/-- **Lemma `lem:exchange`** for families of last vertices.  Let `t` be a paired family, and let
`t'` arise from `t` by exchanging the last vertices at `a` and `b`.  If every port is joined to `a`
or to `b` with respect to `t`, but `a` is not joined to `b`, then all ports are joined with respect
to `t'`. -/
theorem reach_of_swap_last [Finite S] {t t' : S → U} (h : Paired t) {M : PerfMatching S} {a b : S}
    (ha : t' a = t b) (hb : t' b = t a) (ho : ∀ s, s ≠ a → s ≠ b → t' s = t s)
    (hall : ∀ s, Joined t M s a ∨ Joined t M s b) (hab : ¬ Joined t M a b) (x y : S) :
    Joined t' M x y := by
  classical
  have ht : ∀ s, t' s = t (Equiv.swap a b s) := by
    intro s
    by_cases h1 : s = a
    · subst h1; rw [Equiv.swap_apply_left, ha]
    · by_cases h2 : s = b
      · subst h2; rw [Equiv.swap_apply_right, hb]
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2, ho s h1 h2]
  have h' : Paired t' := .of_matching (h.matching.map (Equiv.swap a b)) fun s s' => by
    rw [ht, ht, h.eq_iff, map_mate, Equiv.symm_swap]
    simp only [Equiv.swap_apply_eq_iff, Equiv.swap_apply_self]
  have e' : h'.matching = h.matching.map (Equiv.swap a b) := h'.matching_eq fun s => by
    rw [ht, ht, map_mate, Equiv.symm_swap, Equiv.swap_apply_self, h.apply_mate]
  rw [joined_iff h] at hab
  have n1 : a ≠ b := fun e => hab (e ▸ .refl _)
  have n2 : h.matching.mate b ≠ a := fun e => hab (by rw [← e]; exact reach_symm (.left _ _ _))
  have n3 : h.matching.mate a ≠ b := fun e => n2 (by rw [← e, mate_mate])
  obtain ⟨h1, h2⟩ := reach_of_exchange (A' := h'.matching) hab (fun e => by
      have h3 := congrArg (fun A : PerfMatching S => A.mate a) e
      rw [e'] at h3
      simp only [map_mate, Equiv.symm_swap, Equiv.swap_apply_left] at h3
      rw [Equiv.swap_apply_of_ne_of_ne n2 (h.matching.mate_ne b)] at h3
      exact n1 (h.matching.injective h3).symm) fun z z1 z2 z3 z4 => by
    rw [e', map_mate, Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne z1 z3,
      Equiv.swap_apply_of_ne_of_ne (fun e => z2 (h.matching.mate_eq_iff.1 e))
        fun e => z4 (h.matching.mate_eq_iff.1 e)]
  have key : ∀ s, Joined t' M s a := fun s => by
    rw [joined_iff h']
    rcases hall s with h3 | h3
    · exact h2 _ _ ((joined_iff h).1 h3)
    · exact (h2 _ _ ((joined_iff h).1 h3)).trans (reach_symm h1)
  exact (key x).trans (key y).symm

end Exchange

end Eppdc.Long
