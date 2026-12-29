module

public import Eppdc.SubDefs
public import Eppdc.Systems
public import Eppdc.Matchings
public import Eppdc.MatchingsExtra
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Schemes and their combination with relaxed systems

Section `s:pair` of the paper, subsection *Schemes*.

* `edgeInd`, `edgeCount`: the number of times a word runs through an edge.
* `IsContact`: an old vertex with a new neighbour.
* `Scheme`, `IsScheme`: Definition `pair:scheme`.  The words that end at contacts are listed in
  `fed`, with the contact, the start and the word; the words that end at new vertices are listed
  in `rest`.
* `Accepts`: the scheme accepts a (relaxed) system.
* `Scheme.combine`: the family `𝒲 * Σ`.
* `IsScheme.isArm_append`, `IsScheme.accepts`, `IsScheme.isSystem_combine`:
  Lemma `pair:combine` (i).
-/

@[expose] public section

namespace Eppdc.Pair

open Eppdc SimpleGraph

universe u

variable {V : Type u}

/-! ### Counting edges of words -/

section EdgeCount

variable [DecidableEq V]

/-- The indicator of the event that `uv` is the edge `xy`. -/
def edgeInd (x y u v : V) : ℕ := if (u = x ∧ v = y) ∨ (u = y ∧ v = x) then 1 else 0

theorem edgeInd_comm (x y u v : V) : edgeInd x y u v = edgeInd y x u v := by
  unfold edgeInd; congr 1; exact propext or_comm

/-- The number of steps of the word that run through the edge `uv`. -/
def edgeCount (u v : V) : List V → ℕ
  | x :: y :: l => edgeInd x y u v + edgeCount u v (y :: l)
  | _ => 0

@[simp] theorem edgeCount_nil (u v : V) : edgeCount u v [] = 0 := rfl
@[simp] theorem edgeCount_singleton (u v x : V) : edgeCount u v [x] = 0 := rfl
@[simp] theorem edgeCount_cons_cons (u v x y : V) (l : List V) :
    edgeCount u v (x :: y :: l) = edgeInd x y u v + edgeCount u v (y :: l) := rfl

theorem edgeCount_append_cons (u v b : V) (l q : List V) :
    edgeCount u v (l ++ b :: q) = edgeCount u v (l ++ [b]) + edgeCount u v (b :: q) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons c l =>
      simp only [List.cons_append, edgeCount_cons_cons] at ih ⊢
      rw [ih]; omega

theorem edgeCount_append_of_last {w q : List V} {b : V} (u v : V) (h : w.getLast? = some b) :
    edgeCount u v (w ++ q) = edgeCount u v w + edgeCount u v (b :: q) := by
  obtain ⟨l, rfl⟩ := getLast?_eq_some_iff_append.1 h
  rw [List.append_assoc, List.singleton_append, edgeCount_append_cons]

/-- A path runs through an edge at most once. -/
theorem edgeCount_eq_ite {w : List V} (hw : w.Nodup) (u v : V) :
    edgeCount u v w = if UsesEdge w u v then 1 else 0 := by
  induction w with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l =>
      rw [edgeCount_cons_cons, ih hw.tail]
      by_cases h : (u = a ∧ v = b) ∨ (u = b ∧ v = a)
      · have h' : ¬ UsesEdge (b :: l) u v := by
          intro hu
          have ha := (List.nodup_cons.1 hw).1
          rcases h with ⟨rfl, _⟩ | ⟨_, rfl⟩
          · exact ha hu.mem.1
          · exact ha hu.mem.2
        simp [edgeInd, h, h']
      · have : UsesEdge (a :: b :: l) u v ↔ UsesEdge (b :: l) u v := by
          rw [usesEdge_cons_cons]; exact or_iff_right h
        simp [edgeInd, h, this]

theorem card_filter_usesEdge {ι : Type*} (S : Finset ι) (σ : ι → List V)
    (h : ∀ s ∈ S, (σ s).Nodup) (u v : V) :
    (S.filter fun s => UsesEdge (σ s) u v).card = ∑ s ∈ S, edgeCount u v (σ s) := by
  rw [Finset.card_filter]
  exact Finset.sum_congr rfl fun s hs => (edgeCount_eq_ite (h s hs) u v).symm

end EdgeCount

/-! ### Schemes -/

/-- A contact: an old vertex (a vertex of `W`) with a neighbour outside `W`. -/
def IsContact (E : OGraph V) (W : Finset V) (c : V) : Prop :=
  c ∈ W ∧ ∃ r, r ∉ W ∧ E.graph.Adj c r

/-- A word of a scheme that ends at a contact: the contact `target`, the start that feeds
`target⁺`, and the word itself. -/
@[ext] structure Fed (V : Type u) where
  /-- the contact at which the word ends -/
  target : V
  /-- the start of the word -/
  start : Start V
  /-- the word -/
  word : List V

/-- The data of a scheme: the words that feed the contact starts, and the words that end at new
vertices, each with its start. -/
structure Scheme (V : Type u) where
  /-- the words that end at contacts -/
  fed : List (Fed V)
  /-- the words that end at new vertices -/
  rest : List (Start V × List V)

namespace Scheme

/-- All starts of the scheme. -/
def starts (W : Scheme V) : List (Start V) := W.fed.map Fed.start ++ W.rest.map Prod.fst

variable [DecidableEq V]

/-- The number of times the words of the scheme use the edge `uv`. -/
def edges (W : Scheme V) (u v : V) : ℕ :=
  (W.fed.map fun f => edgeCount u v f.word).sum + (W.rest.map fun p => edgeCount u v p.2).sum

end Scheme

/-- Definition `pair:scheme`.  The old vertices are those of `W₀`. -/
structure IsScheme [DecidableEq V] (E : OGraph V) (W₀ : Finset V) (W : Scheme V) : Prop where
  starts_nodup : W.starts.Nodup
  mem_starts : ∀ s : Start V, s ∈ W.starts ↔
    (s.2 = true ∧ IsContact E W₀ s.1) ∨ (s.1 ∈ E.verts ∧ s.1 ∉ W₀)
  fed_arm : ∀ f ∈ W.fed, IsArm E f.start f.word
  rest_arm : ∀ p ∈ W.rest, IsArm E p.1 p.2
  edges_old : ∀ u ∈ W₀, ∀ v ∈ W₀, W.edges u v = 0
  edges_new : ∀ u v, E.graph.Adj u v → ¬ (u ∈ W₀ ∧ v ∈ W₀) → W.edges u v = 2
  target_nodup : (W.fed.map Fed.target).Nodup
  mem_target : ∀ c, c ∈ W.fed.map Fed.target ↔ IsContact E W₀ c
  fed_last : ∀ f ∈ W.fed, f.word.getLast? = some f.target
  fed_lt : ∀ f ∈ W.fed, ∀ u ∈ f.word, u ∈ W₀ → u = f.target ∨ E.rank u < E.rank f.target
  rest_last : ∀ p ∈ W.rest, ∃ r ∈ E.verts, r ∉ W₀ ∧ p.2.getLast? = some r
  rest_twice : ∀ r ∈ E.verts, r ∉ W₀ → (W.rest.countP fun p => p.2.getLast? = some r) = 2

/-- The word of `f`, continued by the path `Q`, is an arm: `f` accepts `Q`. -/
def AcceptsPath (E : OGraph V) (f : Fed V) (Q : List V) : Prop :=
  IsArm E f.start (f.word ++ Q.tail)

/-- The scheme accepts the family `σ`: at every contact start `c⁺` it accepts the path of `σ`. -/
def Accepts (E : OGraph V) (W : Scheme V) (σ : Start V → List V) : Prop :=
  ∀ f ∈ W.fed, AcceptsPath E f (σ (f.target, true))

open Classical in
/-- The family `𝒲 * Σ`. -/
noncomputable def Scheme.combine (W : Scheme V) (σ : Start V → List V) (s : Start V) : List V :=
  if h : ∃ f ∈ W.fed, f.start = s then h.choose.word ++ (σ (h.choose.target, true)).tail
  else if h : ∃ p ∈ W.rest, p.1 = s then h.choose.2
  else σ s

open Classical in
/-- The start of `D` whose old path is continued by the word at `s`. -/
noncomputable def Scheme.back (W : Scheme V) (s : Start V) : Start V :=
  if h : ∃ f ∈ W.fed, f.start = s then (h.choose.target, true) else s

namespace IsScheme

variable [DecidableEq V] {E : OGraph V} {W₀ : Finset V} {hW₀ : W₀ ⊆ E.verts} {W : Scheme V}
  {σ : Start V → List V} {free : Set (Start V)}

theorem fed_nodup (h : IsScheme E W₀ W) : (W.fed.map Fed.start).Nodup :=
  (List.nodup_append.1 h.starts_nodup).1

theorem rest_nodup (h : IsScheme E W₀ W) : (W.rest.map Prod.fst).Nodup :=
  (List.nodup_append.1 h.starts_nodup).2.1

theorem fed_ne_rest (h : IsScheme E W₀ W) {f : Fed V} {p : Start V × List V} (hf : f ∈ W.fed)
    (hp : p ∈ W.rest) : f.start ≠ p.1 :=
  (List.nodup_append.1 h.starts_nodup).2.2 _ (List.mem_map_of_mem hf) _ (List.mem_map_of_mem hp)

theorem fed_eq_of_start (h : IsScheme E W₀ W) {f g : Fed V} (hf : f ∈ W.fed) (hg : g ∈ W.fed)
    (e : f.start = g.start) : f = g := List.inj_on_of_nodup_map h.fed_nodup hf hg e

/-- Every contact start is fed by exactly one word. -/
theorem fed_eq_of_target (h : IsScheme E W₀ W) {f g : Fed V} (hf : f ∈ W.fed) (hg : g ∈ W.fed)
    (e : f.target = g.target) : f = g := List.inj_on_of_nodup_map h.target_nodup hf hg e

theorem combine_fed (h : IsScheme E W₀ W) (σ : Start V → List V) {f : Fed V} (hf : f ∈ W.fed) :
    W.combine σ f.start = f.word ++ (σ (f.target, true)).tail := by
  have hex : ∃ g ∈ W.fed, g.start = f.start := ⟨f, hf, rfl⟩
  have : hex.choose = f := h.fed_eq_of_start hex.choose_spec.1 hf hex.choose_spec.2
  rw [Scheme.combine, dite_eq_left hex, this]

theorem combine_rest (h : IsScheme E W₀ W) (σ : Start V → List V) {p : Start V × List V}
    (hp : p ∈ W.rest) : W.combine σ p.1 = p.2 := by
  have h0 : ¬ ∃ g ∈ W.fed, g.start = p.1 := fun ⟨g, hg, e⟩ => h.fed_ne_rest hg hp e
  have hex : ∃ g ∈ W.rest, g.1 = p.1 := ⟨p, hp, rfl⟩
  have : hex.choose = p :=
    List.inj_on_of_nodup_map h.rest_nodup hex.choose_spec.1 hp hex.choose_spec.2
  rw [Scheme.combine, dite_eq_right h0, dite_eq_left hex, this]

omit [DecidableEq V] in
theorem combine_other (σ : Start V → List V) {s : Start V} (hs : s ∉ W.starts) :
    W.combine σ s = σ s := by
  simp only [Scheme.starts, List.mem_append, List.mem_map, not_or] at hs
  rw [Scheme.combine, dite_eq_right hs.1, dite_eq_right hs.2]

theorem back_fed (h : IsScheme E W₀ W) {f : Fed V} (hf : f ∈ W.fed) :
    W.back f.start = (f.target, true) := by
  have hex : ∃ g ∈ W.fed, g.start = f.start := ⟨f, hf, rfl⟩
  have : hex.choose = f := h.fed_eq_of_start hex.choose_spec.1 hf hex.choose_spec.2
  rw [Scheme.back, dite_eq_left hex, this]

omit [DecidableEq V] in
theorem back_other {s : Start V} (hs : s ∉ W.starts) : W.back s = s := by
  simp only [Scheme.starts, List.mem_append, List.mem_map, not_or] at hs
  rw [Scheme.back, dite_eq_right hs.1]

theorem contact_of_fed (h : IsScheme E W₀ W) {f : Fed V} (hf : f ∈ W.fed) :
    IsContact E W₀ f.target := (h.mem_target _).1 (List.mem_map_of_mem hf)

/-- The start of a word that ends at the contact `c` is a negative start of a new vertex or the
positive start of a contact `d ≤ c`. -/
theorem fed_start (h : IsScheme E W₀ W) (hlt : ∀ u ∈ W₀, ∀ r ∈ E.verts, r ∉ W₀ → E.rank u < E.rank r)
    {f : Fed V} (hf : f ∈ W.fed) :
    (f.start.2 = false ∧ f.start.1 ∈ E.verts ∧ f.start.1 ∉ W₀) ∨
      (f.start.2 = true ∧ IsContact E W₀ f.start.1 ∧ E.rank f.start.1 ≤ E.rank f.target) := by
  have hc := (h.contact_of_fed hf).1
  have harm := h.fed_arm f hf
  have hlast := h.fed_last f hf
  have hmem : f.target ∈ f.word := List.mem_of_getLast? hlast
  rw [harm.eq_cons, List.mem_cons] at hmem
  have hT := (h.mem_starts f.start).1 (List.mem_append_left _ (List.mem_map_of_mem hf))
  obtain ⟨t, ⟨v, b⟩, w⟩ := f
  simp only at *
  cases b with
  | false =>
    rcases hT with ⟨h1, _⟩ | h1
    · simp at h1
    · exact Or.inl ⟨rfl, h1⟩
  | true =>
    rcases hT with ⟨_, h1⟩ | h1
    · refine Or.inr ⟨rfl, h1, ?_⟩
      rcases hmem with rfl | hm
      · exact le_rfl
      · have := harm.sign _ hm
        rw [signOK_true] at this
        exact this.le
    · exfalso
      rcases hmem with rfl | hm
      · exact h1.2 hc
      · have := harm.sign _ hm
        rw [signOK_true] at this
        have := hlt _ hc _ h1.1 h1.2
        omega

/-- **Lemma `pair:combine` (i)**, first assertion, for one contact: an arm at `c⁺` is accepted. -/
theorem acceptsPath_of_isArm (h : IsScheme E W₀ W)
    (hlt : ∀ u ∈ W₀, ∀ r ∈ E.verts, r ∉ W₀ → E.rank u < E.rank r)
    {f : Fed V} (hf : f ∈ W.fed) {Q : List V} (hQ : IsArm (E.sub W₀ hW₀) (f.target, true) Q) :
    AcceptsPath E f Q := by
  have hc := h.contact_of_fed hf
  have hQE := hQ.eq_cons
  have hch : (f.target :: Q.tail).IsChain E.graph.Adj := by
    have := hQ.isChain
    rw [hQE] at this
    exact this.imp fun _ _ h => h.1
  have hold : ∀ u ∈ Q.tail, u ∈ W₀ ∧ E.rank f.target < E.rank u := fun u hu =>
    ⟨hQ.mem_verts hc.1 u (List.mem_of_mem_tail hu), signOK_true.1 (hQ.sign u hu)⟩
  refine (h.fed_arm f hf).append (h.fed_last f hf) hch hQ.nodup.tail (fun u hu hw => ?_)
    fun u hu => ?_
  · rcases h.fed_lt f hf u hw (hold u hu).1 with rfl | h'
    · exact absurd (hold _ hu).2 (lt_irrefl _)
    · exact absurd (hold u hu).2 (not_lt.2 h'.le)
  · rcases h.fed_start hlt hf with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · simpa [SignOK, h1] using hlt u (hold u hu).1 _ h2 h3
    · simpa [SignOK, h1] using h3.trans_lt (hold u hu).2

/-- A word that begins at a negative start of a new vertex and whose only old vertex is the
contact `c` accepts every path of `D` with first vertex `c`. -/
theorem acceptsPath_of_negative (h : IsScheme E W₀ W)
    (hlt : ∀ u ∈ W₀, ∀ r ∈ E.verts, r ∉ W₀ → E.rank u < E.rank r)
    {f : Fed V} (hf : f ∈ W.fed) (hs : f.start.2 = false) (hold : ∀ u ∈ f.word, u ∈ W₀ → u = f.target)
    {Q : List V} (hQ : IsPathFrom (E.sub W₀ hW₀) f.target Q) : AcceptsPath E f Q := by
  have hc := h.contact_of_fed hf
  have hQE : Q = f.target :: Q.tail := List.eq_cons_of_mem_head? hQ.1
  have hch : (f.target :: Q.tail).IsChain E.graph.Adj := by
    have := hQ.2.1
    rw [hQE] at this
    exact this.imp fun _ _ h => h.1
  have hv : ∀ u ∈ Q.tail, u ∈ W₀ := fun u hu =>
    mem_verts_of_isChain hQ.2.1 (fun v hv => by
      rw [hQ.1] at hv
      obtain rfl : f.target = v := by simpa using hv
      exact hc.1) u (List.mem_of_mem_tail hu)
  have hn : f.target ∉ Q.tail := by
    have := hQ.2.2
    rw [hQE] at this
    exact (List.nodup_cons.1 this).1
  refine (h.fed_arm f hf).append (h.fed_last f hf) hch hQ.2.2.tail (fun u hu hw => ?_)
    fun u hu => ?_
  · exact hn (hold u hw (hv u hu) ▸ hu)
  · rcases h.fed_start hlt hf with ⟨h1, h2, h3⟩ | ⟨h1, _⟩
    · simpa [SignOK, h1] using hlt u (hv u hu) _ h2 h3
    · rw [hs] at h1; cases h1

/-- A scheme accepts a relaxed system as soon as it accepts its paths at the free starts. -/
theorem accepts_of_free (h : IsScheme E W₀ W)
    (hlt : ∀ u ∈ W₀, ∀ r ∈ E.verts, r ∉ W₀ → E.rank u < E.rank r)
    (hσ : IsRelaxedSystem (E.sub W₀ hW₀) free σ)
    (hfree : ∀ f ∈ W.fed, (f.target, true) ∈ free → AcceptsPath E f (σ (f.target, true))) :
    Accepts E W σ := by
  intro f hf
  by_cases hx : (f.target, true) ∈ free
  · exact hfree f hf hx
  · exact h.acceptsPath_of_isArm (hW₀ := hW₀) hlt hf
      (hσ.arm _ (OGraph.mem_starts.2 (h.contact_of_fed hf).1) hx)

/-- **Lemma `pair:combine` (i)**, first assertion: a scheme accepts every system on `D`. -/
theorem accepts (h : IsScheme E W₀ W)
    (hlt : ∀ u ∈ W₀, ∀ r ∈ E.verts, r ∉ W₀ → E.rank u < E.rank r)
    (hσ : IsSystem (E.sub W₀ hW₀) σ) : Accepts E W σ := fun _ hf =>
  h.acceptsPath_of_isArm (hW₀ := hW₀) hlt hf
    (hσ.arm _ (OGraph.mem_starts.2 (h.contact_of_fed hf).1))

end IsScheme

/-- A path of a relaxed system. -/
theorem relaxed_isPathFrom [DecidableEq V] {D : OGraph V} {free : Set (Start V)}
    {σ : Start V → List V} (hσ : IsRelaxedSystem D free σ) {s : Start V} (hs : s ∈ D.starts) :
    IsPathFrom D s.1 (σ s) := by
  by_cases h : s ∈ free
  · exact hσ.path s hs h
  · have := hσ.arm s hs h
    exact ⟨this.1, this.isChain, this.nodup⟩

/-- Every system is a relaxed system. -/
theorem isRelaxedSystem_of_isSystem [DecidableEq V] {D : OGraph V} {σ : Start V → List V}
    (hσ : IsSystem D σ) (free : Set (Start V)) : IsRelaxedSystem D free σ where
  arm s hs _ := hσ.arm s hs
  path s hs _ := ⟨(hσ.arm s hs).1, (hσ.arm s hs).isChain, (hσ.arm s hs).nodup⟩
  edge_twice := hσ.edge_twice
  term_twice := hσ.term_twice

namespace IsScheme

variable [DecidableEq V] {E : OGraph V} {W₀ : Finset V} {hW₀ : W₀ ⊆ E.verts} {W : Scheme V}
  {σ : Start V → List V} {free : Set (Start V)}

theorem mem_contactStarts (h : IsScheme E W₀ W) {s : Start V} :
    s ∈ W.fed.map (fun f => (f.target, true)) ↔ s.2 = true ∧ IsContact E W₀ s.1 := by
  rw [← h.mem_target]
  obtain ⟨v, b⟩ := s
  simp only [List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨f, hf, rfl, rfl⟩; exact ⟨rfl, f, hf, rfl⟩
  · rintro ⟨rfl, f, hf, rfl⟩; exact ⟨f, hf, rfl, rfl⟩

/-- Summing a function of the words over all starts of `𝒲 * Σ`. -/
theorem sum_combine (h : IsScheme E W₀ W) (hW₀ : W₀ ⊆ E.verts) (σ : Start V → List V)
    (F : List V → ℕ) :
    ∑ s ∈ E.starts, F (W.combine σ s) + (W.fed.map fun f => F (σ (f.target, true))).sum =
      ∑ s ∈ (E.sub W₀ hW₀).starts, F (σ s) +
        (W.fed.map fun f => F (f.word ++ (σ (f.target, true)).tail)).sum +
        (W.rest.map fun p => F p.2).sum := by
  set C : List (Start V) := W.fed.map fun f => (f.target, true) with hC
  have hCn : C.Nodup := by
    have : C = (W.fed.map Fed.target).map fun c => (c, true) := by simp [hC, Function.comp_def]
    rw [this]
    exact h.target_nodup.map fun a b e => (Prod.mk.inj e).1
  have hsub1 : W.starts.toFinset ⊆ E.starts := by
    intro s hs
    rw [List.mem_toFinset, h.mem_starts] at hs
    rw [OGraph.mem_starts]
    exact hs.elim (fun h => hW₀ h.2.1) fun h => h.1
  have hsub2 : C.toFinset ⊆ (E.sub W₀ hW₀).starts := by
    intro s hs
    rw [List.mem_toFinset, hC, h.mem_contactStarts] at hs
    rw [OGraph.mem_starts]
    exact hs.2.1
  have hO : E.starts \ W.starts.toFinset = (E.sub W₀ hW₀).starts \ C.toFinset := by
    ext s
    have e : s.1 ∈ (E.sub W₀ hW₀).verts ↔ s.1 ∈ W₀ := Iff.rfl
    simp only [Finset.mem_sdiff, List.mem_toFinset, hC, h.mem_contactStarts, OGraph.mem_starts,
      h.mem_starts, e]
    have := @hW₀ s.1
    tauto
  have h1 := Finset.sum_sdiff (f := fun s => F (W.combine σ s)) hsub1
  have h2 := Finset.sum_sdiff (f := fun s => F (σ s)) hsub2
  have h3 : ∑ s ∈ E.starts \ W.starts.toFinset, F (W.combine σ s) =
      ∑ s ∈ (E.sub W₀ hW₀).starts \ C.toFinset, F (σ s) := by
    rw [← hO]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [combine_other σ fun hs' => (Finset.mem_sdiff.1 hs).2 (List.mem_toFinset.2 hs')]
  rw [List.sum_toFinset _ h.starts_nodup] at h1
  rw [List.sum_toFinset _ hCn] at h2
  have h4 : (W.starts.map fun s => F (W.combine σ s)).sum =
      (W.fed.map fun f => F (f.word ++ (σ (f.target, true)).tail)).sum +
        (W.rest.map fun p => F p.2).sum := by
    rw [Scheme.starts, List.map_append, List.sum_append, List.map_map, List.map_map]
    congr 2
    · exact List.map_congr_left fun f hf => by simp [h.combine_fed σ hf]
    · exact List.map_congr_left fun p hp => by simp [h.combine_rest σ hp]
  have h5 : (C.map fun s => F (σ s)).sum = (W.fed.map fun f => F (σ (f.target, true))).sum := by
    rw [hC, List.map_map]; rfl
  omega

theorem rel_path (h : IsScheme E W₀ W) (hσ : IsRelaxedSystem (E.sub W₀ hW₀) free σ) {f : Fed V}
    (hf : f ∈ W.fed) : IsPathFrom (E.sub W₀ hW₀) f.target (σ (f.target, true)) :=
  relaxed_isPathFrom hσ (OGraph.mem_starts.2 (h.contact_of_fed hf).1)

theorem getLast?_combine_fed (h : IsScheme E W₀ W) (hσ : IsRelaxedSystem (E.sub W₀ hW₀) free σ)
    {f : Fed V} (hf : f ∈ W.fed) :
    (f.word ++ (σ (f.target, true)).tail).getLast? = (σ (f.target, true)).getLast? := by
  rw [getLast?_append_of_last (h.fed_last f hf),
    ← List.eq_cons_of_mem_head? (h.rel_path hσ hf).1]

/-- **Lemma `pair:combine` (i)**, second assertion: if the scheme accepts the relaxed system `Σ`,
then `𝒲 * Σ` is a system. -/
theorem isSystem_combine (h : IsScheme E W₀ W)
    (hfree : ∀ s ∈ free, s ∈ (E.sub W₀ hW₀).starts → s.2 = true ∧ IsContact E W₀ s.1)
    (hσ : IsRelaxedSystem (E.sub W₀ hW₀) free σ) (hacc : Accepts E W σ) :
    IsSystem E (W.combine σ) := by
  have harm : ∀ s ∈ E.starts, IsArm E s (W.combine σ s) := by
    intro s hs
    by_cases hW : s ∈ W.starts
    · rcases List.mem_append.1 hW with hW | hW
      · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hW
        rw [h.combine_fed σ hf]
        exact hacc f hf
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hW
        rw [h.combine_rest σ hp]
        exact h.rest_arm p hp
    · rw [combine_other σ hW]
      rw [h.mem_starts] at hW
      push Not at hW
      have hsD : s ∈ (E.sub W₀ hW₀).starts :=
        OGraph.mem_starts.2 (hW.2 (OGraph.mem_starts.1 hs))
      have hnf : s ∉ free := fun hx => hW.1 (hfree s hx hsD).1 (hfree s hx hsD).2
      have := hσ.arm s hsD hnf
      exact ⟨this.1, this.isChain.imp fun _ _ h => h.1, this.nodup, this.sign⟩
  refine ⟨harm, fun u v huv => ?_, fun v hv => ?_⟩
  · rw [card_filter_usesEdge _ _ fun s hs => (harm s hs).nodup]
    have h1 := h.sum_combine hW₀ σ (edgeCount u v)
    have h2 : (W.fed.map fun f => edgeCount u v (f.word ++ (σ (f.target, true)).tail)) =
        W.fed.map fun f => edgeCount u v f.word + edgeCount u v (σ (f.target, true)) := by
      refine List.map_congr_left fun f hf => ?_
      rw [edgeCount_append_of_last u v (h.fed_last f hf),
        ← List.eq_cons_of_mem_head? (h.rel_path hσ hf).1]
    rw [h2, List.sum_map_add] at h1
    have h3 := card_filter_usesEdge (E.sub W₀ hW₀).starts σ
      (fun s hs => (relaxed_isPathFrom hσ hs).2.2) u v
    by_cases ho : u ∈ W₀ ∧ v ∈ W₀
    · rw [hσ.edge_twice u v ⟨huv, ho⟩] at h3
      have h4 := h.edges_old u ho.1 v ho.2
      unfold Scheme.edges at h4
      omega
    · have h4 := h.edges_new u v huv ho
      unfold Scheme.edges at h4
      have h5 : ∑ s ∈ (E.sub W₀ hW₀).starts, edgeCount u v (σ s) = 0 := by
        rw [← h3, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro s hs hu
        exact ho (hu.rel (relaxed_isPathFrom hσ hs).2.1).2
      omega
  · have hF : ∀ (S : Finset (Start V)) (τ : Start V → List V),
        (S.filter fun s => (τ s).getLast? = some v).card =
          ∑ s ∈ S, if (τ s).getLast? = some v then 1 else 0 := fun S τ => Finset.card_filter _ _
    rw [hF]
    have h1 := h.sum_combine hW₀ σ fun w => if w.getLast? = some v then 1 else 0
    have h2 : (W.fed.map fun f =>
        if (f.word ++ (σ (f.target, true)).tail).getLast? = some v then 1 else 0) =
        W.fed.map fun f => if (σ (f.target, true)).getLast? = some v then 1 else 0 :=
      List.map_congr_left fun f hf => by rw [h.getLast?_combine_fed hσ hf]
    rw [h2] at h1
    have h3 := hF (E.sub W₀ hW₀).starts σ
    have h6 : (W.rest.map fun p => if p.2.getLast? = some v then 1 else 0).sum =
        W.rest.countP fun p => p.2.getLast? = some v := by
      generalize W.rest = L
      induction L with
      | nil => simp
      | cons p L ih =>
        rw [List.map_cons, List.sum_cons, ih, List.countP_cons]
        by_cases hp : p.2.getLast? = some v <;> simp [hp, add_comm]
    by_cases ho : v ∈ W₀
    · rw [hσ.term_twice v ho] at h3
      have h7 : (W.rest.countP fun p => p.2.getLast? = some v) = 0 := by
        rw [List.countP_eq_zero]
        intro p hp hpv
        obtain ⟨r, _, hr, hr'⟩ := h.rest_last p hp
        rw [decide_eq_true_eq, hr', Option.some_inj] at hpv
        exact hr (hpv ▸ ho)
      omega
    · have h7 := h.rest_twice v hv ho
      have h8 : (∑ s ∈ (E.sub W₀ hW₀).starts, if (σ s).getLast? = some v then 1 else 0) = 0 := by
        rw [← h3, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro s hs hu
        have hp := relaxed_isPathFrom hσ hs
        refine ho (mem_verts_of_isChain hp.2.1 (fun x hx => ?_) v (List.mem_of_getLast? hu))
        rw [hp.1] at hx
        obtain rfl : s.1 = x := by simpa using hx
        exact OGraph.mem_starts.1 hs
      omega

end IsScheme

end Eppdc.Pair
