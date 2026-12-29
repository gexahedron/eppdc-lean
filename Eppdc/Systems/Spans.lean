module

public import Eppdc.Systems.Terminal
public import Mathlib.Data.Finset.Max

/-!
# Decreasing spans

* `SpanState D P`: the invariant (a), (b), (c) of the procedure in the proof of `lem:spans`,
  when `P` is the set of processed edges `(u, v)`, `u < v`.
* `SpanState.step`: processing one edge.
* `SpanWords D`, `exists_spanWords`: Lemma `lem:spans` (Decreasing spans).
* `SpanWords.append`: the continuation of the words (paragraph on `F`-words).  It is applied to
  a spanning subgraph through `SpanWords (D.restrict F hF)`.
-/

@[expose] public section

namespace Eppdc

open SimpleGraph

universe u

variable {V : Type u}

/-- The state of the procedure of `lem:spans` after the edges in `P` have been processed:
`word s` is the word that belongs to the start `s`, and `slot s` is the slot that holds it. -/
structure SpanState (D : OGraph V) (P : Finset (V × V)) where
  /-- the word of a start -/
  word : D.Port → List V
  /-- the slot that holds the word of a start -/
  slot : Equiv.Perm D.Port
  arm : ∀ s, IsArm D s.1 (word s)
  zigzag : ∀ s, IsZigzag D (word s)
  processed : ∀ s u v, UsesEdge (word s) u v → (u, v) ∈ P ∨ (v, u) ∈ P
  last_eq : ∀ s, (word s).getLast? = some (slot s).1.1
  slot_of_trivial : ∀ s, word s = [s.1.1] → slot s = s
  sign_of_last : ∀ s l a b, word s = l ++ [a, b] →
    ((slot s).1.2 = true ↔ D.rank b < D.rank a)
  edge_twice : ∀ u v, (u, v) ∈ P →
    ∃ s t, s ≠ t ∧ ∀ r, UsesEdge (word r) u v ↔ r = s ∨ r = t

namespace SpanState

variable {D : OGraph V} {P : Finset (V × V)}

/-- Before the first exchange all words are trivial. -/
def init (D : OGraph V) : SpanState D ∅ where
  word s := [s.1.1]
  slot := Equiv.refl _
  arm s := IsArm.singleton _
  zigzag s := by simp
  processed s u v h := by simp at h
  last_eq s := by simp
  slot_of_trivial s _ := rfl
  sign_of_last s l a b h := by
    have := congrArg List.length h
    simp at this
  edge_twice u v h := by simp at h

/-- The extension of one word in an exchange: the word in the slot `(b, ε)` is extended by the
letter `c`, where `c` lies on the side `ε` of `b` and every processed neighbour of `b` on that
side lies beyond `c`. -/
theorem extend (S : SpanState D P) {s : D.Port} {b c : V} {ε : Bool}
    (hslot : (S.slot s).1 = (b, ε)) (hadj : D.graph.Adj b c) (hside : SignOK D (b, ε) c)
    (hP : ∀ a, UsesEdge (S.word s) a b → SignOK D (b, ε) a → Btw D a b c) :
    IsArm D s.1 (S.word s ++ [c]) ∧ IsZigzag D (S.word s ++ [c]) := by
  have hlast : (S.word s).getLast? = some b := by rw [S.last_eq, hslot]
  rcases (S.arm s).trivial_or with hw | ⟨l, a, b', hw⟩
  · have hs := S.slot_of_trivial s hw
    rw [hs] at hslot
    rw [hw, hslot]
    exact ⟨isArm_pair.2 ⟨hadj, hside⟩, by simp⟩
  · obtain rfl : b' = b := by rw [hw] at hlast; simpa using hlast
    have hz := S.zigzag s
    have harm := S.arm s
    have hsgn := S.sign_of_last s l a b' hw
    have hne : D.rank a ≠ D.rank b' := by
      have h : D.graph.Adj a b' := by
        refine harm.adj_of_usesEdge ?_
        rw [hw]; exact usesEdge_append_pair
      exact fun e => h.ne (D.rank_injOn (D.adj_mem h).1 (D.adj_mem h).2 e)
    have hbtw : Btw D a b' c := by
      refine hP a (by rw [hw]; exact usesEdge_append_pair) ?_
      rw [hslot] at hsgn
      cases ε
      · simp at hsgn ⊢; omega
      · simpa using hsgn
    rw [hw] at hz harm ⊢
    have e : l ++ [a, b'] ++ [c] = l ++ a :: b' :: [c] := by simp
    rw [e]
    refine ⟨hz.isArm_append (by simpa using hadj) (by simpa using hadj.ne) (by simpa using hbtw)
      harm, ?_⟩
    exact isZigzag_append_triple.2 ⟨hz, hbtw⟩

/-- **One exchange.**  The edge `uv` with `u < v` is processed after the edges in `P`, all of
which have at least the span of `uv`. -/
theorem step [DecidableEq V] (S : SpanState D P) {u v : V} (huv : D.graph.Adj u v)
    (hlt : D.rank u < D.rank v) (hnot : (u, v) ∉ P)
    (hPE : ∀ e ∈ P, D.graph.Adj e.1 e.2 ∧ D.rank e.1 < D.rank e.2)
    (hspan : ∀ e ∈ P, D.rank v - D.rank u ≤ D.rank e.2 - D.rank e.1) :
    Nonempty (SpanState D (insert (u, v) P)) := by
  obtain ⟨hu, hv⟩ := D.adj_mem huv
  -- the two slots
  let p : D.Port := ⟨(u, true), hu⟩
  let q : D.Port := ⟨(v, false), hv⟩
  have hpq : p ≠ q := fun h => by simpa [p, q] using congrArg (fun s : D.Port => s.1.2) h
  let w : D.Port → List V := fun s =>
    if S.slot s = p then S.word s ++ [v] else if S.slot s = q then S.word s ++ [u] else S.word s
  let slot : Equiv.Perm D.Port := S.slot.trans (Equiv.swap p q)
  have hwp : ∀ s, S.slot s = p → w s = S.word s ++ [v] ∧ slot s = q := fun s h => by
    simp [w, slot, h]
  have hwq : ∀ s, S.slot s = q → w s = S.word s ++ [u] ∧ slot s = p := fun s h => by
    simp [w, slot, h, hpq.symm]
  have hwo : ∀ s, S.slot s ≠ p → S.slot s ≠ q → w s = S.word s ∧ slot s = S.slot s :=
    fun s h h' => by simp [w, slot, h, h', Equiv.swap_apply_of_ne_of_ne]
  have hlp : ∀ s, S.slot s = p → (S.word s).getLast? = some u := fun s h => by
    rw [S.last_eq, h]
  have hlq : ∀ s, S.slot s = q → (S.word s).getLast? = some v := fun s h => by
    rw [S.last_eq, h]
  have hEp : ∀ s, S.slot s = p →
      IsArm D s.1 (S.word s ++ [v]) ∧ IsZigzag D (S.word s ++ [v]) := by
    intro s h
    refine S.extend (b := u) (ε := true) (by rw [h]) huv (by simpa using hlt) ?_
    intro a ha hs
    rw [signOK_true] at hs
    rcases S.processed s a u ha with h' | h'
    · have := (hPE _ h').2; simp only at this; omega
    · have h1 := hspan _ h'
      have h2 : D.rank v ≠ D.rank a := fun e => hnot (by
        rwa [D.rank_injOn hv (D.adj_mem (hPE _ h').1).2 e])
      simp only at h1
      unfold Btw; omega
  have hEq : ∀ s, S.slot s = q →
      IsArm D s.1 (S.word s ++ [u]) ∧ IsZigzag D (S.word s ++ [u]) := by
    intro s h
    refine S.extend (b := v) (ε := false) (by rw [h]) huv.symm (by simpa using hlt) ?_
    intro a ha hs
    rw [signOK_false] at hs
    rcases S.processed s a v ha with h' | h'
    · have h1 := hspan _ h'
      have h2 : D.rank u ≠ D.rank a := fun e => hnot (by
        rwa [D.rank_injOn hu (D.adj_mem (hPE _ h').1).1 e])
      simp only at h1
      unfold Btw; omega
    · have := (hPE _ h').2; simp only at this; omega
  have hnew : ∀ s, ¬ UsesEdge (S.word s) u v := by
    intro s h
    rcases S.processed s u v h with h' | h'
    · exact hnot h'
    · have := (hPE _ h').2; simp only at this; omega
  -- edges of the new words
  have hedge : ∀ s x y, UsesEdge (w s) x y ↔ UsesEdge (S.word s) x y ∨
      ((S.slot s = p ∨ S.slot s = q) ∧ ((x = u ∧ y = v) ∨ (x = v ∧ y = u))) := by
    intro s x y
    by_cases h : S.slot s = p
    · rw [(hwp s h).1, usesEdge_concat_of_last (hlp s h)]; simp [h]
    · by_cases h' : S.slot s = q
      · rw [(hwq s h').1, usesEdge_concat_of_last (hlq s h')]; simp [h', or_comm]
      · rw [(hwo s h h').1]; simp [h, h']
  refine ⟨⟨w, slot, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro s
    by_cases h : S.slot s = p
    · rw [(hwp s h).1]; exact (hEp s h).1
    · by_cases h' : S.slot s = q
      · rw [(hwq s h').1]; exact (hEq s h').1
      · rw [(hwo s h h').1]; exact S.arm s
  · intro s
    by_cases h : S.slot s = p
    · rw [(hwp s h).1]; exact (hEp s h).2
    · by_cases h' : S.slot s = q
      · rw [(hwq s h').1]; exact (hEq s h').2
      · rw [(hwo s h h').1]; exact S.zigzag s
  · intro s x y h
    simp only [Finset.mem_insert, Prod.mk.injEq]
    rcases (hedge s x y).1 h with h | ⟨_, h | h⟩
    · rcases S.processed s x y h with h | h <;> simp [h]
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl h.symm)
  · intro s
    by_cases h : S.slot s = p
    · rw [(hwp s h).1, (hwp s h).2]; simp [q]
    · by_cases h' : S.slot s = q
      · rw [(hwq s h').1, (hwq s h').2]; simp [p]
      · rw [(hwo s h h').1, (hwo s h h').2]; exact S.last_eq s
  · intro s hs
    by_cases h : S.slot s = p
    · rw [(hwp s h).1] at hs
      have := congrArg List.length hs
      simp [(S.arm s).ne_nil] at this
    · by_cases h' : S.slot s = q
      · rw [(hwq s h').1] at hs
        have := congrArg List.length hs
        simp [(S.arm s).ne_nil] at this
      · rw [(hwo s h h').2]
        exact S.slot_of_trivial s (by rw [← (hwo s h h').1, hs])
  · intro s l a b hs
    by_cases h : S.slot s = p
    · rw [(hwp s h).1] at hs
      rw [(hwp s h).2]
      obtain ⟨l', hl'⟩ := getLast?_eq_some_iff_append.1 (hlp s h)
      rw [hl'] at hs
      have e : l' ++ [u] ++ [v] = l' ++ [u, v] := by simp
      rw [e] at hs
      obtain ⟨-, hs⟩ := List.append_inj' hs (by simp)
      simp only [List.cons.injEq, and_true] at hs
      obtain ⟨rfl, rfl⟩ := hs
      simp only [q, Bool.false_eq_true, false_iff]; omega
    · by_cases h' : S.slot s = q
      · rw [(hwq s h').1] at hs
        rw [(hwq s h').2]
        obtain ⟨l', hl'⟩ := getLast?_eq_some_iff_append.1 (hlq s h')
        rw [hl'] at hs
        have e : l' ++ [v] ++ [u] = l' ++ [v, u] := by simp
        rw [e] at hs
        obtain ⟨-, hs⟩ := List.append_inj' hs (by simp)
        simp only [List.cons.injEq, and_true] at hs
        obtain ⟨rfl, rfl⟩ := hs
        simp only [p, true_iff]; omega
      · rw [(hwo s h h').2]
        exact S.sign_of_last s l a b (by rw [← (hwo s h h').1, hs])
  · intro x y hxy
    rcases Finset.mem_insert.1 hxy with hxy' | hxy'
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy'
      refine ⟨S.slot.symm p, S.slot.symm q, fun h => hpq (S.slot.symm.injective h), fun r => ?_⟩
      rw [hedge, Equiv.eq_symm_apply, Equiv.eq_symm_apply]
      simp [hnew r]
    · obtain ⟨s, t, hst, h⟩ := S.edge_twice x y hxy'
      refine ⟨s, t, hst, fun r => ?_⟩
      rw [hedge, ← h r]
      have h1 := (hPE _ hxy').2
      simp only at h1
      refine or_iff_left ?_
      rintro ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact hnot hxy'
      · omega

end SpanState

/-- The words and the permutation of `lem:spans`. -/
structure SpanWords [DecidableEq V] (D : OGraph V) where
  /-- the word `W_s` -/
  word : Start V → List V
  /-- the permutation `π` -/
  perm : Equiv.Perm D.Port
  isSystem : IsSystem D word
  zigzag : ∀ s ∈ D.starts, IsZigzag D (word s)
  last_eq : ∀ s : D.Port, (word s.1).getLast? = some (perm s).1.1
  perm_of_trivial : ∀ s : D.Port, word s.1 = [s.1.1] → perm s = s
  sign_of_last : ∀ (s : D.Port) (l : List V) (a b : V), word s.1 = l ++ [a, b] →
    ((perm s).1.2 = true ↔ D.rank b < D.rank a)

variable [DecidableEq V]

/-- The state in which all edges have been processed. -/
theorem exists_spanState (D : OGraph V) : ∃ P : Finset (V × V), Nonempty (SpanState D P) ∧
    ∀ u v, D.graph.Adj u v → D.rank u < D.rank v → (u, v) ∈ P := by
  classical
  let E : Finset (V × V) := (D.verts ×ˢ D.verts).filter fun e =>
    D.graph.Adj e.1 e.2 ∧ D.rank e.1 < D.rank e.2
  have key : ∀ P : Finset (V × V), (∀ e ∈ P, D.graph.Adj e.1 e.2 ∧ D.rank e.1 < D.rank e.2) →
      Nonempty (SpanState D P) := by
    intro P
    refine Finset.induction_on_max_value (fun e : V × V => D.rank e.1 - D.rank e.2) P
      (fun _ => ⟨SpanState.init D⟩) ?_
    rintro ⟨u, v⟩ P hnot hmax ih hE
    obtain ⟨S⟩ := ih fun e he => hE e (Finset.mem_insert_of_mem he)
    obtain ⟨h1, h2⟩ := hE (u, v) (Finset.mem_insert_self _ _)
    refine S.step h1 h2 hnot (fun e he => hE e (Finset.mem_insert_of_mem he)) fun e he => ?_
    have := hmax e he
    simp only at this
    omega
  refine ⟨E, key E fun e he => (Finset.mem_filter.1 he).2, fun u v h hr => ?_⟩
  exact Finset.mem_filter.2 ⟨Finset.mem_product.2 (D.adj_mem h), h, hr⟩

/-- **Lemma `lem:spans`** (Decreasing spans).  Every ordered graph has a system of zigzags `W_s`
and a permutation `π` of its starts such that `W_s` ends at the origin of `π(s)`, `π(s) = s` if
`W_s` is trivial, and otherwise the sign of `π(s)` records the direction from which `W_s` reaches
its terminal vertex. -/
theorem exists_spanWords (D : OGraph V) : Nonempty (SpanWords D) := by
  classical
  obtain ⟨P, ⟨S⟩, hP⟩ := exists_spanState D
  let word : Start V → List V := fun s => if h : s.1 ∈ D.verts then S.word ⟨s, h⟩ else []
  have hw : ∀ s : D.Port, word s.1 = S.word s := fun s => by simp [word, s.2]
  refine ⟨⟨word, S.slot, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩⟩
  · intro s hs
    have := S.arm ⟨s, OGraph.mem_starts.1 hs⟩
    rwa [← hw] at this
  · intro u v huv
    rw [card_filter_starts_eq_two]
    simp only [hw]
    rcases lt_trichotomy (D.rank u) (D.rank v) with h | h | h
    · exact S.edge_twice u v (hP u v huv h)
    · exact absurd (D.rank_injOn (D.adj_mem huv).1 (D.adj_mem huv).2 h) huv.ne
    · simp only [usesEdge_comm (u := u)]
      exact S.edge_twice v u (hP v u huv.symm h)
  · intro v hv
    rw [card_filter_starts_eq_two]
    refine ⟨S.slot.symm ⟨(v, true), hv⟩, S.slot.symm ⟨(v, false), hv⟩,
      fun h => by simpa using S.slot.symm.injective h, fun r => ?_⟩
    rw [hw, S.last_eq, Equiv.eq_symm_apply, Equiv.eq_symm_apply]
    obtain ⟨⟨x, ε⟩, hx⟩ := S.slot r
    cases ε <;> simp [Subtype.ext_iff]
  · intro s hs
    have := S.zigzag ⟨s, OGraph.mem_starts.1 hs⟩
    rwa [← hw] at this
  · intro s; rw [hw]; exact S.last_eq s
  · intro s h; exact S.slot_of_trivial s (by rw [← hw, h])
  · intro s l a b h; exact S.sign_of_last s l a b (by rw [← hw, h])

namespace SpanWords

variable {D : OGraph V} (W : SpanWords D)

theorem arm (s : D.Port) : IsArm D s.1 (W.word s.1) :=
  W.isSystem.arm s.1 (OGraph.mem_starts.2 s.2)

theorem isZigzag (s : D.Port) : IsZigzag D (W.word s.1) :=
  W.zigzag s.1 (OGraph.mem_starts.2 s.2)

/-- A nontrivial word ends with the origin of `π(s)`. -/
theorem eq_origin {s : D.Port} {l : List V} {a b : V} (h : W.word s.1 = l ++ [a, b]) :
    (W.perm s).1.1 = b := by
  have := W.last_eq s
  rw [h] at this
  simpa using this.symm

/-- The last assertion of `lem:spans`: the terminal matching pairs `π⁻¹(v⁻)` with `π⁻¹(v⁺)`. -/
theorem terminalMatching_mate (s : D.Port) :
    W.isSystem.terminalMatching.mate s = W.perm.symm (D.flipMatching.mate (W.perm s)) := by
  rw [IsSystem.mate_eq_iff, W.last_eq, W.last_eq, Equiv.apply_symm_apply]
  refine ⟨fun h => D.flipMatching.mate_ne (W.perm s) ?_, rfl⟩
  simpa using congrArg W.perm h

/-- The terminal matching of the span words is the matching `{v⁻, v⁺}` transported by `π⁻¹`. -/
theorem terminalMatching_eq :
    W.isSystem.terminalMatching = D.flipMatching.map W.perm.symm := by
  ext s : 1
  rw [W.terminalMatching_mate, PerfMatching.map_mate, Equiv.symm_symm]

/-- A vertex strictly between the last two vertices of a nontrivial word satisfies the sign
condition of `π(s)`. -/
theorem signOK_perm {s : D.Port} {l : List V} {a b x : V} (h : W.word s.1 = l ++ [a, b])
    (hx : Btw D a b x) : SignOK D (W.perm s).1 x := by
  have h1 := W.eq_origin h
  have h2 := W.sign_of_last s l a b h
  generalize W.perm s = t at h1 h2
  obtain ⟨⟨v, ε⟩, hv⟩ := t
  obtain rfl : v = b := h1
  unfold Btw at hx
  cases ε
  · simp at h2 ⊢; omega
  · simp at h2 ⊢; omega

/-- **Continuation of the words of `lem:spans`** (paragraph on `F`-words).  Let `b :: q` be a path
of a graph `H` that starts at the terminal vertex `b` of `W_s`.  Suppose that the vertices of `q`
satisfy the sign condition of `s` if `W_s` is trivial, and lie strictly between the last two
vertices of `W_s` otherwise.  Then `W_s q` is a path of `D.graph ⊔ H`, its vertices after the
first satisfy the sign condition of `s`, and those of `q` satisfy the sign condition of `π(s)`. -/
theorem append {H : SimpleGraph V} (s : D.Port) {q : List V}
    (hqc : ((W.perm s).1.1 :: q).IsChain H.Adj) (hqn : ((W.perm s).1.1 :: q).Nodup)
    (h1 : W.word s.1 = [s.1.1] → ∀ u ∈ q, SignOK D s.1 u)
    (h2 : ∀ l a b, W.word s.1 = l ++ [a, b] → ∀ u ∈ q, Btw D a b u) :
    (W.word s.1 ++ q).head? = some s.1.1 ∧
      (W.word s.1 ++ q).IsChain (D.graph ⊔ H).Adj ∧ (W.word s.1 ++ q).Nodup ∧
      (∀ u ∈ (W.word s.1 ++ q).tail, SignOK D s.1 u) ∧
      ∀ u ∈ q, SignOK D (W.perm s).1 u := by
  obtain ⟨e1, e2, e3, e4⟩ := (W.arm s).append_of_zigzag (W.isZigzag s) (W.last_eq s) hqc hqn h1
    fun l a h => h2 l a _ h
  refine ⟨e1, e2, e3, e4, fun u hu => ?_⟩
  rcases (W.arm s).trivial_or with h | ⟨l, a, b, h⟩
  · rw [W.perm_of_trivial s h]; exact h1 h u hu
  · exact W.signOK_perm h (h2 l a b h u hu)

end SpanWords

/-- **`F`-words continued in `D`.**  The words of the spanning subgraph `F` of `D`, continued by
paths of `D` under the hypotheses of `SpanWords.append`, are arms of `D`. -/
theorem SpanWords.isArm_append {D : OGraph V} {F : SimpleGraph V} {hF : F ≤ D.graph}
    (W : SpanWords (D.restrict F hF)) (s : (D.restrict F hF).Port) {q : List V}
    (hqc : ((W.perm s).1.1 :: q).IsChain D.graph.Adj) (hqn : ((W.perm s).1.1 :: q).Nodup)
    (h1 : W.word s.1 = [s.1.1] → ∀ u ∈ q, SignOK D s.1 u)
    (h2 : ∀ l a b, W.word s.1 = l ++ [a, b] → ∀ u ∈ q, Btw D a b u) :
    IsArm D s.1 (W.word s.1 ++ q) ∧ IsArm D (W.perm s).1 ((W.perm s).1.1 :: q) := by
  obtain ⟨e1, e2, e3, e4, e5⟩ := W.append s hqc hqn h1 h2
  refine ⟨⟨e1, e2.imp fun _ _ h => ?_, e3, e4⟩, ⟨rfl, hqc, hqn, e5⟩⟩
  rcases h with h | h
  · exact hF h
  · exact h

end Eppdc
