module

public import Eppdc.SystemDefs

/-!
# Words, arms and zigzags: basic library

* `signOK_true`, `signOK_false`, `IsArm.*`: the elementary properties of arms
  (Definition `def:arm` of the paper).
* `UsesEdge`: symmetry, behaviour under `cons`, `append`, `reverse`.
* `Btw D a b x`: the vertex `x` lies strictly between `a` and `b`.
* `IsZigzag`: unfolding lemmas for `cons` and for extension at the end.
* `IsZigzag.isPath_append`, `IsZigzag.isArm_append`: Lemma `lem:zigzag`
  (Continuing a zigzag).
* `IsArm.append_of_zigzag`: the uniform statement for trivial and nontrivial words,
  in which the continuation may use the edges of another graph.
-/

@[expose] public section

namespace Eppdc

open SimpleGraph

universe u

variable {V : Type u} {D : OGraph V} {s : Start V} {w q l : List V} {a b c u v x y : V}

/-! ### Starts and the sign condition -/

@[simp] theorem OGraph.mem_starts : s ∈ D.starts ↔ s.1 ∈ D.verts := by
  simp [OGraph.starts]

@[simp] theorem signOK_true : SignOK D (v, true) u ↔ D.rank v < D.rank u := by simp [SignOK]

@[simp] theorem signOK_false : SignOK D (v, false) u ↔ D.rank u < D.rank v := by simp [SignOK]

/-- The sign condition is never satisfied by the origin. -/
theorem SignOK.ne_origin (h : SignOK D s u) : u ≠ s.1 := by
  rintro rfl
  simp [SignOK] at h

/-! ### Last vertices -/

/-- A word with last letter `b` is `l ++ [b]`. -/
theorem getLast?_eq_some_iff_append : w.getLast? = some b ↔ ∃ l, w = l ++ [b] :=
  List.getLast?_eq_some_iff

/-- A nonempty word is a letter, or it ends with two letters. -/
theorem word_cases (hw : w ≠ []) : (∃ a, w = [a]) ∨ ∃ l a b, w = l ++ [a, b] := by
  rcases List.eq_nil_or_concat w with h | ⟨l, b, rfl⟩
  · exact absurd h hw
  · rcases List.eq_nil_or_concat l with rfl | ⟨l', a, rfl⟩
    · exact Or.inl ⟨b, by simp⟩
    · exact Or.inr ⟨l', a, b, by simp⟩

@[simp] theorem getLast?_append_pair : (l ++ [a, b]).getLast? = some b := by simp

/-- The last letter after a continuation. -/
theorem getLast?_append_of_last (h : w.getLast? = some b) :
    (w ++ q).getLast? = (b :: q).getLast? := by
  obtain ⟨l, rfl⟩ := getLast?_eq_some_iff_append.1 h
  rw [List.append_assoc, List.singleton_append, List.getLast?_append_of_ne_nil _ (by simp)]

/-! ### Chains -/

/-- Two chain words that share the letter `b` can be glued. -/
theorem isChain_append_of_last {R : V → V → Prop} (h : w.getLast? = some b)
    (hw : w.IsChain R) (hq : (b :: q).IsChain R) : (w ++ q).IsChain R := by
  obtain ⟨l, rfl⟩ := getLast?_eq_some_iff_append.1 h
  rw [List.append_assoc, List.singleton_append]
  exact List.isChain_split.2 ⟨hw, hq⟩

/-- A chain word of at least two letters of an ordered graph lies in its vertex set. -/
theorem mem_verts_of_isChain (hw : w.IsChain D.graph.Adj) (h0 : ∀ v, w.head? = some v → v ∈ D.verts) :
    ∀ u ∈ w, u ∈ D.verts := by
  induction w with
  | nil => simp
  | cons a l ih =>
    intro u hu
    rcases List.mem_cons.1 hu with rfl | hu
    · exact h0 _ rfl
    · refine ih hw.tail ?_ u hu
      intro v hv
      cases l with
      | nil => simp at hv
      | cons b l =>
        obtain rfl : b = v := by simpa using hv
        exact (D.adj_mem (List.isChain_cons_cons.1 hw).1).2

/-! ### Edges of words -/

theorem usesEdge_comm : UsesEdge w u v ↔ UsesEdge w v u := or_comm

theorem UsesEdge.symm (h : UsesEdge w u v) : UsesEdge w v u := usesEdge_comm.1 h

@[simp] theorem not_usesEdge_nil : ¬ UsesEdge ([] : List V) u v := by simp [UsesEdge]

@[simp] theorem not_usesEdge_singleton : ¬ UsesEdge [a] u v := by simp [UsesEdge]

@[simp] theorem usesEdge_cons_cons : UsesEdge (a :: b :: l) u v ↔
    ((u = a ∧ v = b) ∨ (u = b ∧ v = a)) ∨ UsesEdge (b :: l) u v := by
  simp only [UsesEdge, List.tail_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq]
  tauto

/-- The edges of a word that is cut at the letter `b`. -/
theorem usesEdge_append_cons :
    UsesEdge (l ++ b :: q) u v ↔ UsesEdge (l ++ [b]) u v ∨ UsesEdge (b :: q) u v := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons a' l =>
      simp only [List.cons_append, usesEdge_cons_cons] at ih ⊢
      rw [ih]; tauto

/-- The edges of a word continued from its last letter `b`. -/
theorem usesEdge_append_of_last (h : w.getLast? = some b) :
    UsesEdge (w ++ q) u v ↔ UsesEdge w u v ∨ UsesEdge (b :: q) u v := by
  obtain ⟨l, rfl⟩ := getLast?_eq_some_iff_append.1 h
  rw [List.append_assoc, List.singleton_append, usesEdge_append_cons]

/-- The edges of a word continued by one letter. -/
theorem usesEdge_concat_of_last (h : w.getLast? = some b) :
    UsesEdge (w ++ [c]) u v ↔ UsesEdge w u v ∨ (u = b ∧ v = c) ∨ (u = c ∧ v = b) := by
  rw [usesEdge_append_of_last h]; simp

@[simp] theorem usesEdge_reverse : UsesEdge w.reverse u v ↔ UsesEdge w u v := by
  induction w with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l =>
      rw [List.reverse_cons, usesEdge_concat_of_last (b := b) (by simp), ih, usesEdge_cons_cons]
      tauto

theorem UsesEdge.append_right (h : UsesEdge w u v) : UsesEdge (w ++ q) u v := by
  rcases List.eq_nil_or_concat w with rfl | ⟨l, b, rfl⟩
  · simp at h
  · exact (usesEdge_append_of_last (b := b) (by simp)).2 (Or.inl h)

theorem UsesEdge.cons (h : UsesEdge w u v) : UsesEdge (a :: w) u v := by
  cases w with
  | nil => simp at h
  | cons b l => exact usesEdge_cons_cons.2 (Or.inr h)

theorem UsesEdge.append_left (h : UsesEdge w u v) : UsesEdge (q ++ w) u v := by
  induction q with
  | nil => exact h
  | cons a q ih => exact ih.cons

/-- An edge of a chain word is an edge of the graph. -/
theorem UsesEdge.rel {G : SimpleGraph V} (h : UsesEdge w u v) (hw : w.IsChain G.Adj) :
    G.Adj u v := by
  induction w with
  | nil => simp at h
  | cons a l ih =>
    cases l with
    | nil => simp at h
    | cons b l =>
      obtain ⟨hab, hl⟩ := List.isChain_cons_cons.1 hw
      rcases usesEdge_cons_cons.1 h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | h
      · exact hab
      · exact hab.symm
      · exact ih h hl

/-- The ends of an edge of a word are letters of the word. -/
theorem UsesEdge.mem (h : UsesEdge w u v) : u ∈ w ∧ v ∈ w := by
  rcases h with h | h
  · exact ⟨(List.of_mem_zip h).1, List.mem_of_mem_tail (List.of_mem_zip h).2⟩
  · exact ⟨List.mem_of_mem_tail (List.of_mem_zip h).2, (List.of_mem_zip h).1⟩

/-- The last edge of a word. -/
theorem usesEdge_append_pair : UsesEdge (l ++ [a, b]) a b := by
  rw [usesEdge_append_cons]; simp

/-! ### Arms -/

namespace IsArm

theorem head? (h : IsArm D s w) : w.head? = some s.1 := h.1

theorem isChain (h : IsArm D s w) : w.IsChain D.graph.Adj := h.2.1

theorem nodup (h : IsArm D s w) : w.Nodup := h.2.2.1

theorem sign (h : IsArm D s w) : ∀ u ∈ w.tail, SignOK D s u := h.2.2.2

theorem ne_nil (h : IsArm D s w) : w ≠ [] := by
  rintro rfl
  simpa using h.1

/-- An arm at `s` is the origin of `s` followed by its tail. -/
theorem eq_cons (h : IsArm D s w) : w = s.1 :: w.tail :=
  List.eq_cons_of_mem_head? h.1

/-- The trivial word is an arm at both starts of its vertex. -/
@[simp] protected theorem singleton (s : Start V) : IsArm D s [s.1] := by simp [IsArm]

/-- A one-letter arm consists of the origin. -/
theorem eq_of_singleton (h : IsArm D s [a]) : a = s.1 := by simpa using h.1

/-- An arm is trivial or it ends with two letters. -/
theorem trivial_or (h : IsArm D s w) : w = [s.1] ∨ ∃ l a b, w = l ++ [a, b] := by
  rcases word_cases h.ne_nil with ⟨a, rfl⟩ | h'
  · exact Or.inl (by rw [h.eq_of_singleton])
  · exact Or.inr h'

/-- The vertices of an arm belong to the ordered graph if the origin does. -/
theorem mem_verts (h : IsArm D s w) (hs : s.1 ∈ D.verts) : ∀ u ∈ w, u ∈ D.verts :=
  mem_verts_of_isChain h.isChain fun v hv => by
    rw [h.1] at hv
    obtain rfl : s.1 = v := by simpa using hv
    exact hs

/-- An arm has a terminal vertex, which belongs to the ordered graph. -/
theorem exists_last (h : IsArm D s w) (hs : s.1 ∈ D.verts) :
    ∃ v ∈ D.verts, w.getLast? = some v :=
  ⟨w.getLast h.ne_nil, h.mem_verts hs _ (List.getLast_mem _), List.getLast?_eq_some_getLast _⟩

/-- An edge of an arm is an edge of the graph. -/
theorem adj_of_usesEdge (h : IsArm D s w) (he : UsesEdge w u v) : D.graph.Adj u v :=
  he.rel h.isChain

/-- The reversal of an arm is a path. -/
theorem reverse_isPath (h : IsArm D s w) :
    w.reverse.IsChain D.graph.Adj ∧ w.reverse.Nodup := by
  refine ⟨List.isChain_reverse.2 (h.isChain.imp fun _ _ h => ?_), List.nodup_reverse.2 h.nodup⟩
  exact h.symm

/-- An initial part of an arm is an arm. -/
theorem of_append (h : IsArm D s (w ++ q)) (hw : w ≠ []) : IsArm D s w := by
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hw
  refine ⟨by simpa using h.1, (List.isChain_append.1 h.isChain).1,
    (List.nodup_append.1 h.nodup).1, fun u hu => h.sign u ?_⟩
  simp only [List.tail_cons, List.cons_append] at hu ⊢
  exact List.mem_append_left _ hu

/-- Appending a path to an arm at its terminal vertex. -/
protected theorem append (h : IsArm D s w) (hb : w.getLast? = some b)
    (hc : (b :: q).IsChain D.graph.Adj) (hn : q.Nodup) (hd : ∀ u ∈ q, u ∉ w)
    (hs : ∀ u ∈ q, SignOK D s u) : IsArm D s (w ++ q) := by
  refine ⟨by rw [List.head?_append_of_ne_nil _ h.ne_nil]; exact h.1,
    isChain_append_of_last hb h.isChain hc,
    List.nodup_append.2 ⟨h.nodup, hn, fun x hx y hy hxy => hd y hy (hxy ▸ hx)⟩, fun u hu => ?_⟩
  rw [List.tail_append_of_ne_nil h.ne_nil] at hu
  rcases List.mem_append.1 hu with hu | hu
  · exact h.sign u hu
  · exact hs u hu

end IsArm

/-- A description of the arms at `s` as words `s.1 :: l`. -/
theorem isArm_cons : IsArm D s (a :: l) ↔
    a = s.1 ∧ (s.1 :: l).IsChain D.graph.Adj ∧ l.Nodup ∧ ∀ u ∈ l, SignOK D s u := by
  constructor
  · intro h
    obtain rfl : a = s.1 := by simpa using h.1
    exact ⟨rfl, h.isChain, (List.nodup_cons.1 h.nodup).2, h.sign⟩
  · rintro ⟨rfl, hc, hn, hs⟩
    exact ⟨rfl, hc, List.nodup_cons.2 ⟨fun h => (hs _ h).ne_origin rfl, hn⟩, hs⟩

/-- An edge as an arm. -/
theorem isArm_pair : IsArm D s [s.1, b] ↔ D.graph.Adj s.1 b ∧ SignOK D s b := by
  simp [isArm_cons]

/-! ### Strict betweenness and zigzags -/

/-- The vertex `x` lies strictly between `a` and `b` in the order of `D`. -/
def Btw (D : OGraph V) (a b x : V) : Prop :=
  (D.rank a < D.rank x ∧ D.rank x < D.rank b) ∨ (D.rank b < D.rank x ∧ D.rank x < D.rank a)

theorem btw_comm : Btw D a b x ↔ Btw D b a x := or_comm

theorem Btw.symm (h : Btw D a b x) : Btw D b a x := btw_comm.1 h

theorem Btw.ne_left (h : Btw D a b x) : x ≠ a := by
  rintro rfl
  rcases h with h | h <;> omega

theorem Btw.ne_right (h : Btw D a b x) : x ≠ b := h.symm.ne_left

/-- If `c` is between `a` and `b`, a vertex between `b` and `c` is between `a` and `b`. -/
theorem Btw.trans (h : Btw D a b c) (h' : Btw D b c x) : Btw D a b x := by
  unfold Btw at *; omega

/-- A vertex between `s.1` and `b` lies on the same side of `s.1` as `b`. -/
theorem Btw.signOK (h : Btw D s.1 b x) (hb : SignOK D s b) : SignOK D s x := by
  obtain ⟨v, _ | _⟩ := s <;> simp only [signOK_true, signOK_false, Btw] at * <;> omega

@[simp] theorem isZigzag_nil : IsZigzag D [] := by simp [IsZigzag]

@[simp] theorem isZigzag_singleton : IsZigzag D [a] := by simp [IsZigzag]

@[simp] theorem isZigzag_pair : IsZigzag D [a, b] := by simp [IsZigzag]

theorem isZigzag_cons_cons_cons :
    IsZigzag D (a :: b :: c :: l) ↔ Btw D a b c ∧ IsZigzag D (b :: c :: l) := by
  simp only [IsZigzag, Btw]

/-- Words of length at most two are zigzags. -/
theorem isZigzag_of_length_le_two (h : w.length ≤ 2) : IsZigzag D w := by
  match w, h with
  | [], _ => simp
  | [_], _ => simp
  | [_, _], _ => simp

theorem IsZigzag.of_cons (h : IsZigzag D (a :: l)) : IsZigzag D l := by
  match l, h with
  | [], _ => simp
  | [_], _ => simp
  | _ :: _ :: _, h => exact (isZigzag_cons_cons_cons.1 h).2

/-- Cutting a zigzag at an edge `ab`. -/
theorem isZigzag_append_pair_append :
    IsZigzag D (w ++ a :: b :: q) ↔ IsZigzag D (w ++ [a, b]) ∧ IsZigzag D (a :: b :: q) := by
  induction w with
  | nil => simp
  | cons c w ih =>
    match w with
    | [] => simp [isZigzag_cons_cons_cons]
    | [d] =>
      simp only [List.cons_append, List.nil_append, isZigzag_cons_cons_cons] at ih ⊢
      rw [ih]; tauto
    | d :: e :: w =>
      simp only [List.cons_append, isZigzag_cons_cons_cons] at ih ⊢
      rw [ih]; tauto

/-- A zigzag remains a zigzag if a vertex strictly between its last two is added. -/
theorem isZigzag_append_triple :
    IsZigzag D (w ++ [a, b, c]) ↔ IsZigzag D (w ++ [a, b]) ∧ Btw D a b c := by
  rw [isZigzag_append_pair_append, isZigzag_cons_cons_cons]; simp

theorem IsZigzag.append_left (h : IsZigzag D (w ++ q)) : IsZigzag D q := by
  induction w with
  | nil => exact h
  | cons a w ih => exact ih h.of_cons

theorem IsZigzag.append_right (h : IsZigzag D (w ++ q)) : IsZigzag D w := by
  match w with
  | [] => simp
  | [_] => simp
  | a :: b :: w =>
    rcases word_cases (w := a :: b :: w) (by simp) with ⟨_, h'⟩ | ⟨l, c, d, h'⟩
    · simp at h'
    · rw [h'] at h ⊢
      rw [List.append_assoc] at h
      exact (isZigzag_append_pair_append.1 h).1

/-- The nested intervals in the proof of `lem:zigzag`: a vertex strictly between the last two
vertices of a zigzag is strictly between the first two. -/
theorem IsZigzag.btw_first (h : IsZigzag D (x :: y :: l)) (hl : x :: y :: l = w ++ [a, b])
    (hu : Btw D a b u) : Btw D x y u := by
  induction l generalizing x y w with
  | nil =>
    have : w = [] := by
      have := congrArg List.length hl
      simp at this
      exact this
    subst this
    simp only [List.nil_append, List.cons.injEq, and_true] at hl
    obtain ⟨rfl, rfl⟩ := hl
    exact hu
  | cons z l ih =>
    cases w with
    | nil => simp at hl
    | cons w₀ w =>
      simp only [List.cons_append, List.cons.injEq] at hl
      obtain ⟨h1, h2⟩ := isZigzag_cons_cons_cons.1 h
      exact h1.trans (ih h2 hl.2)

/-- The intervals of a zigzag contain none of its earlier vertices: a vertex strictly between
the last two vertices of a zigzag does not lie on it. -/
theorem IsZigzag.not_mem (h : IsZigzag D (w ++ [a, b])) (hu : Btw D a b u) :
    u ∉ w ++ [a, b] := by
  induction w with
  | nil => simp [hu.ne_left, hu.ne_right]
  | cons c w ih =>
    have h2 := ih h.of_cons
    obtain ⟨y, l, hl⟩ : ∃ y l, w ++ [a, b] = y :: l := List.exists_cons_of_ne_nil (by simp)
    have h1 : Btw D c y u :=
      IsZigzag.btw_first (l := l) (w := c :: w) (by simpa [hl] using h) (by simp [hl]) hu
    simp only [List.cons_append, List.mem_cons, not_or]
    exact ⟨h1.ne_left, h2⟩

/-- The second assertion of `lem:zigzag`: vertices strictly between the last two vertices of a
zigzag that satisfies the sign condition of `s` satisfy it as well. -/
theorem IsZigzag.signOK (h : IsZigzag D (w ++ [a, b])) (h0 : (w ++ [a, b]).head? = some s.1)
    (hs : ∀ u ∈ (w ++ [a, b]).tail, SignOK D s u) (hu : Btw D a b u) : SignOK D s u := by
  obtain ⟨x, y, l, hl⟩ : ∃ x y l, w ++ [a, b] = x :: y :: l := by
    match w with
    | [] => exact ⟨a, b, [], rfl⟩
    | [c] => exact ⟨c, a, [b], rfl⟩
    | c :: d :: w => exact ⟨c, d, w ++ [a, b], rfl⟩
  have hb := IsZigzag.btw_first (hl ▸ h) hl.symm hu
  rw [hl] at h0 hs
  obtain rfl : x = s.1 := by simpa using h0
  exact hb.signOK (hs y (by simp))

/-- **Lemma `lem:zigzag`** (Continuing a zigzag), first assertion.  If `w ++ [a, b]` is a zigzag
path and `b :: q` is a path whose vertices in `q` lie strictly between `a` and `b`, then the
concatenation is a path. The graph `G` is arbitrary; only the order of `D` is used. -/
theorem IsZigzag.isPath_append {G : SimpleGraph V} (hz : IsZigzag D (w ++ [a, b]))
    (hc : (w ++ [a, b]).IsChain G.Adj) (hn : (w ++ [a, b]).Nodup)
    (hqc : (b :: q).IsChain G.Adj) (hqn : (b :: q).Nodup) (hq : ∀ u ∈ q, Btw D a b u) :
    (w ++ a :: b :: q).IsChain G.Adj ∧ (w ++ a :: b :: q).Nodup := by
  have e : w ++ a :: b :: q = (w ++ [a, b]) ++ q := by simp
  rw [e]
  exact ⟨isChain_append_of_last (by simp) hc hqc, List.nodup_append.2 ⟨hn,
    (List.nodup_cons.1 hqn).2, fun x hx y hy hxy => hz.not_mem (hq y hy) (hxy ▸ hx)⟩⟩

/-- **Lemma `lem:zigzag`** (Continuing a zigzag), last assertion: if the zigzag is an arm at
`s`, then so is the concatenation. -/
theorem IsZigzag.isArm_append (hz : IsZigzag D (w ++ [a, b]))
    (hqc : (b :: q).IsChain D.graph.Adj) (hqn : (b :: q).Nodup) (hq : ∀ u ∈ q, Btw D a b u)
    (h : IsArm D s (w ++ [a, b])) : IsArm D s (w ++ a :: b :: q) := by
  have e : w ++ a :: b :: q = (w ++ [a, b]) ++ q := by simp
  rw [e]
  exact h.append (by simp) hqc (List.nodup_cons.1 hqn).2 (fun u hu => hz.not_mem (hq u hu))
    fun u hu => hz.signOK h.1 h.sign (hq u hu)

/-- The companion of `lem:zigzag` for a one-letter word: the trivial arm at `s` is continued by
any arm at `s`. -/
theorem isArm_singleton_append (h : IsArm D s (s.1 :: q)) : IsArm D s ([s.1] ++ q) := h

/-- **Continuation of an arm by edges of another graph.**  Let the zigzag `w` be an arm of `D`
at `s` with last vertex `b`, and let `b :: q` be a path of a graph `H`.  Suppose that the
vertices of `q` satisfy the sign condition of `s` if `w` is trivial, and lie strictly between
the last two vertices of `w` otherwise.  Then `w ++ q` is a path of `D.graph ⊔ H` whose vertices
after the first satisfy the sign condition of `s`. -/
theorem IsArm.append_of_zigzag {H : SimpleGraph V} (h : IsArm D s w) (hz : IsZigzag D w)
    (hb : w.getLast? = some b) (hqc : (b :: q).IsChain H.Adj) (hqn : (b :: q).Nodup)
    (h1 : w = [s.1] → ∀ u ∈ q, SignOK D s u)
    (h2 : ∀ l a, w = l ++ [a, b] → ∀ u ∈ q, Btw D a b u) :
    (w ++ q).head? = some s.1 ∧ (w ++ q).IsChain (D.graph ⊔ H).Adj ∧ (w ++ q).Nodup ∧
      ∀ u ∈ (w ++ q).tail, SignOK D s u := by
  have key : ∀ u ∈ q, u ∉ w ∧ SignOK D s u := by
    intro u hu
    rcases h.trivial_or with hw | ⟨l, a, b', hw⟩
    · have := h1 hw u hu
      exact ⟨by rw [hw]; simpa using this.ne_origin, this⟩
    · obtain rfl : b' = b := by rw [hw] at hb; simpa using hb
      have := h2 l a hw u hu
      subst hw
      exact ⟨hz.not_mem this, hz.signOK h.1 h.sign this⟩
  refine ⟨by rw [List.head?_append_of_ne_nil _ h.ne_nil]; exact h.1,
    isChain_append_of_last hb (h.isChain.imp fun _ _ h => Or.inl h)
      (hqc.imp fun _ _ h => Or.inr h),
    List.nodup_append.2 ⟨h.nodup, (List.nodup_cons.1 hqn).2,
      fun x hx y hy hxy => (key y hy).1 (hxy ▸ hx)⟩, fun u hu => ?_⟩
  rw [List.tail_append_of_ne_nil h.ne_nil] at hu
  rcases List.mem_append.1 hu with hu | hu
  · exact h.sign u hu
  · exact (key u hu).2

end Eppdc
