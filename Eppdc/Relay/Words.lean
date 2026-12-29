module

public import Eppdc.Branch.Assemble

/-!
# Words with multiplicities, and sweeps

All constructions of Section `s:stack` concatenate given paths.  To verify the conditions on edges and
terminal vertices we count with multiplicities.

* `ec w a b`: how often the word `w` traverses the edge `ab`; `ec_app`: it is additive under
  concatenation.
* `lc w y`: `1` if `w` ends at `y`, and `0` otherwise.
* `Arm G P o w`: `w` is a path of `G` that starts at `o` and whose later vertices have the property `P`.
* `st K`: the starts of the vertices in `K`.
* `exists_sweep`: all contacts of a vertex `z` outside `K` are served one after another by the arms on
  one side.  This is the common part of the constructions in `cuts:single`.
-/

@[expose] public section

namespace Eppdc.Relay

open Eppdc SimpleGraph Joining Branch

universe u

variable {V : Type u}

/-! ### Multiplicities -/

section Count

variable [DecidableEq V]

/-- How often the word `w` traverses the edge `ab`. -/
def ec : List V → V → V → ℕ
  | x :: y :: l, a, b => (if s(x, y) = s(a, b) then 1 else 0) + ec (y :: l) a b
  | _, _, _ => 0

/-- `1` if the word `w` ends at `y`, and `0` otherwise. -/
def lc (w : List V) (y : V) : ℕ := if w.getLast? = some y then 1 else 0

variable {w q : List V} {a b c x y : V}

@[simp] theorem ec_nil : ec ([] : List V) a b = 0 := rfl

@[simp] theorem ec_singleton : ec [x] a b = 0 := rfl

theorem ec_cons_cons (l : List V) :
    ec (x :: y :: l) a b = (if s(x, y) = s(a, b) then 1 else 0) + ec (y :: l) a b := rfl

theorem ec_pair : ec [x, y] a b = if s(x, y) = s(a, b) then 1 else 0 := by simp [ec_cons_cons]

theorem ec_cons (h : q.head? = some y) : ec (x :: q) a b = ec [x, y] a b + ec q a b := by
  rw [List.eq_cons_of_mem_head? h, ec_cons_cons, ec_pair]

/-- The word `w` followed by the continuation `q`, which starts at the last vertex of `w`. -/
def app (w q : List V) : List V := w ++ q.tail

theorem ec_app (h : w.getLast? = some c) (hq : q.head? = some c) :
    ec (app w q) a b = ec w a b + ec q a b := by
  unfold app
  induction w with
  | nil => cases h
  | cons x w ih =>
    cases w with
    | nil =>
      obtain rfl : x = c := by simpa using h
      rw [List.singleton_append, ← List.eq_cons_of_mem_head? hq]; simp
    | cons y w =>
      have := ih (by simpa using h)
      simp only [List.cons_append, ec_cons_cons] at this ⊢
      rw [this]; omega

theorem ec_eq_zero (h : ¬ UsesEdge w a b) : ec w a b = 0 := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    cases w with
    | nil => rfl
    | cons y w =>
      rw [usesEdge_cons_cons] at h
      push Not at h
      rw [ec_cons_cons, ih h.2, ite_eq_right]
      rw [Sym2.eq_iff]
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact h.1.1 rfl rfl
      · exact h.1.2 rfl rfl

theorem ec_eq (h : w.Nodup) : ec w a b = if UsesEdge w a b then 1 else 0 := by
  by_cases hu : UsesEdge w a b
  · rw [ite_eq_left hu]
    induction w with
    | nil => simp at hu
    | cons x w ih =>
      cases w with
      | nil => simp at hu
      | cons y w =>
        rw [ec_cons_cons]
        rw [usesEdge_cons_cons] at hu
        by_cases h1 : UsesEdge (y :: w) a b
        · rw [ih (List.nodup_cons.1 h).2 h1, ite_eq_right]
          have hx := (List.nodup_cons.1 h).1
          rw [Sym2.eq_iff]
          rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact hx h1.mem.1
          · exact hx h1.mem.2
        · rw [ec_eq_zero h1, ite_eq_left]
          have := hu.resolve_right h1
          rw [Sym2.eq_iff]; tauto
  · rw [ite_eq_right hu, ec_eq_zero hu]

theorem ec_comm : ec w a b = ec w b a := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    cases w with
    | nil => rfl
    | cons y w => rw [ec_cons_cons, ec_cons_cons, ih, Sym2.eq_swap (a := a)]

theorem lc_congr (h : w.getLast? = q.getLast?) : lc w y = lc q y := by rw [lc, lc, h]

end Count

/-! ### Paths with a restricted range -/

/-- `w` is a path of `G` that starts at `o` and whose later vertices have the property `P`. -/
def Arm (G : SimpleGraph V) (P : V → Prop) (o : V) (w : List V) : Prop :=
  w.head? = some o ∧ w.IsChain G.Adj ∧ w.Nodup ∧ ∀ u ∈ w.tail, P u

namespace Arm

variable {G : SimpleGraph V} {P Q : V → Prop} {o c x : V} {w q : List V}

theorem head (h : Arm G P o w) : w.head? = some o := h.1

theorem eq_cons (h : Arm G P o w) : w = o :: w.tail := List.eq_cons_of_mem_head? h.1

theorem ne_nil (h : Arm G P o w) : w ≠ [] := fun e => by rw [e] at h; cases h.1

theorem mem_self (h : Arm G P o w) : o ∈ w := by rw [h.eq_cons]; exact List.mem_cons_self

theorem mem (h : Arm G P o w) {u : V} (hu : u ∈ w) : u = o ∨ P u := by
  rw [h.eq_cons] at hu
  exact (List.mem_cons.1 hu).imp id (h.2.2.2 u)

theorem mono (h : Arm G P o w) (hPQ : ∀ u ∈ w.tail, P u → Q u) : Arm G Q o w :=
  ⟨h.1, h.2.1, h.2.2.1, fun u hu => hPQ u hu (h.2.2.2 u hu)⟩

theorem imp (h : Arm G P o w) (hPQ : ∀ u, P u → Q u) : Arm G Q o w := h.mono fun u _ => hPQ u

theorem trivial (G : SimpleGraph V) (P : V → Prop) (o : V) : Arm G P o [o] := by simp [Arm]

theorem pair (h : G.Adj o x) (hx : P x) : Arm G P o [o, x] := by simp [Arm, h, h.ne, hx]

theorem ex_last (h : Arm G P o w) : ∃ c, w.getLast? = some c ∧ (c = o ∨ P c) := by
  have hc := List.getLast?_eq_some_getLast h.ne_nil
  exact ⟨_, hc, h.mem (List.mem_of_getLast? hc)⟩

theorem last (h : Arm G P o w) (hc : w.getLast? = some c) : c = o ∨ P c :=
  h.mem (List.mem_of_getLast? hc)

/-- A path that ends at its first vertex is trivial. -/
theorem eq_trivial (h : Arm G P o w) (hc : w.getLast? = some o) : w = [o] :=
  eq_singleton_of_last h.2.2.1 h.1 hc

theorem two_le (h : Arm G P o w) (hc : w.getLast? ≠ some o) : 2 ≤ w.length := by
  by_contra h1
  have h2 := h.eq_cons
  rw [h2] at h1
  have h3 : w.tail = [] := by
    rw [← List.length_eq_zero_iff]; simp at h1 ⊢; omega
  rw [h3] at h2
  exact hc (by rw [h2]; rfl)

theorem last_ne (h : Arm G P o w) (hl : 2 ≤ w.length) : w.getLast? ≠ some o := fun e => by
  rw [h.eq_trivial e] at hl; simp at hl

/-- A path prolonged at its beginning. -/
theorem cons (h : Arm G P o w) (hx : G.Adj x o) (hn : x ∉ w) (ho : Q o)
    (hPQ : ∀ u ∈ w.tail, P u → Q u) : Arm G Q x (x :: w) := by
  refine ⟨rfl, ?_, List.nodup_cons.2 ⟨hn, h.2.2.1⟩, fun u hu => ?_⟩
  · rw [h.eq_cons, List.isChain_cons_cons, ← h.eq_cons]
    exact ⟨hx, h.2.1⟩
  · have hu : u ∈ w := hu
    rw [h.eq_cons] at hu
    rcases List.mem_cons.1 hu with rfl | hu
    · exact ho
    · exact hPQ u hu (h.2.2.2 u hu)

/-- The concatenation of two paths that have only the joint in common. -/
theorem app (h : Arm G P o w) (hc : w.getLast? = some c) (h' : Arm G Q c q)
    (hd : ∀ u ∈ q.tail, u ∉ w) (hQ : ∀ u ∈ q.tail, P u) : Arm G P o (app w q) := by
  have e := h'.eq_cons
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Relay.app, h.eq_cons]; rfl
  · refine isChain_append_of_last hc h.2.1 ?_
    rw [← e]; exact h'.2.1
  · have h1 := h'.2.2.1
    rw [e] at h1
    exact List.nodup_append'.2 ⟨h.2.2.1, (List.nodup_cons.1 h1).2, fun u hu hu' => hd u hu' hu⟩
  · intro u hu
    rw [Relay.app, h.eq_cons] at hu
    rcases List.mem_append.1 (by simpa using hu : u ∈ w.tail ++ q.tail) with hu | hu
    · exact h.2.2.2 u hu
    · exact hQ u hu

theorem last_app (hc : w.getLast? = some c) (h' : Arm G Q c q) :
    (Relay.app w q).getLast? = q.getLast? := getLast?_append_tail hc h'.1

/-- The part of a path after one of its vertices. -/
theorem split (h : Arm G P o w) (hx : x ∈ w) : ∃ l q, w = Relay.app l q ∧ l.getLast? = some x ∧
    Arm G P o l ∧ Arm G P x q ∧ (∀ u ∈ q.tail, u ∉ l) := by
  obtain ⟨l, q, rfl⟩ := List.append_of_mem hx
  have e : l ++ x :: q = Relay.app (l ++ [x]) (x :: q) := by simp [Relay.app]
  have h1 := h.2.1
  have h2 := h.2.2.1
  have h3 := h.2.2.2
  have h4 := List.nodup_append'.1 h2
  have hd : ∀ u ∈ q, u ∉ l ++ [x] := fun u hu hu' => by
    rcases List.mem_append.1 hu' with hu' | hu'
    · exact h4.2.2 hu' (List.mem_cons_of_mem _ hu)
    · obtain rfl := List.mem_singleton.1 hu'
      exact (List.nodup_cons.1 h4.2.1).1 hu
  have ht : ∀ u ∈ q, P u := fun u hu => h3 u (by
    cases l with
    | nil => exact hu
    | cons y l => simp [hu])
  refine ⟨l ++ [x], x :: q, e, by simp, ⟨?_, ?_, ?_, ?_⟩, ⟨rfl, ?_, h4.2.1, ht⟩, hd⟩
  · cases l with
    | nil => simpa using h.1
    | cons y l => simpa using h.1
  · rw [show l ++ x :: q = (l ++ [x]) ++ q by simp] at h1
    exact h1.left_of_append
  · rw [show l ++ x :: q = (l ++ [x]) ++ q by simp] at h2
    exact (List.nodup_append'.1 h2).1
  · intro u hu
    refine h3 u ?_
    cases l with
    | nil => simp at hu
    | cons y l => simp at hu ⊢; tauto
  · exact h1.right_of_append

variable [DecidableEq V]

/-- A path does not traverse an edge that is not an edge of `G`, or has an end off the path. -/
theorem ec_zero (h : Arm G P o w) {a b : V}
    (hab : ¬ (G.Adj a b ∧ (a = o ∨ P a) ∧ (b = o ∨ P b))) : ec w a b = 0 :=
  ec_eq_zero fun hu => hab ⟨hu.rel h.2.1, h.mem hu.mem.1, h.mem hu.mem.2⟩

end Arm

/-! ### Starts -/

/-- The starts of the vertices in `K`. -/
def st (K : Finset V) : Finset (Start V) := K ×ˢ Finset.univ

@[simp] theorem mem_st {K : Finset V} {s : Start V} : s ∈ st K ↔ s.1 ∈ K := by simp [st]

/-- Starts of different vertices are different. -/
theorem startNe {u v : V} (h : u ≠ v) (b b' : Bool) : ((u, b) : Start V) ≠ (v, b') :=
  fun e => h (congrArg Prod.fst e)

theorem memNe {u v : V} {K : Finset V} (h : u ∈ K) (h' : v ∉ K) : u ≠ v := fun e => h' (e ▸ h)

/-! ### Sweeps -/

section Sweep

variable [DecidableEq V]

/-- The data of a sweep, see `exists_sweep`. -/
structure IsSweep (G : SimpleGraph V) (ρ : V → ℤ) (K : Finset V) (z : V) (ε : Bool) (p : Start V)
    (f : Start V → List V) (T : Finset V) (f' : Start V → List V) (π : Equiv.Perm (Start V)) :
    Prop where
  same : ∀ s, s ≠ p → (s.2 = ε → s.1 ∉ T) → f' s = f s ∧ π s = s
  last : ∀ s, (f' s).getLast? = (f (π s)).getLast?
  arm : ∀ u ∈ K, Arm G (fun y => y = z ∨ (y ∈ K ∧ ρ u < ρ y)) u (f' (u, ε))
  dep : Arm G (fun y => y ∈ K ∧ ∃ t ∈ T, ρ t ≤ ρ y) z (f' p)
  edge : ∀ S : Finset (Start V), p ∈ S → (∀ t ∈ T, (t, ε) ∈ S) → ∀ a b,
    ∑ s ∈ S, ec (f' s) a b = ∑ s ∈ S, ec (f s) a b + 2 * ∑ t ∈ T, ec [t, z] a b
  top : ∀ t ∈ T, (∀ y ∈ T, ρ y ≤ ρ t) → f' (t, ε) = [t, z] ∧ π (t, ε) = p

/-- **The sweep** (common part of `cuts:single`).  Let `f` be a family of paths in which the paths at
the starts `(u, ε)`, for `u ∈ K`, consist of `u` and vertices of `K` that come later in the order `ρ`,
and in which the path at the start `p` of `z ∉ K` is trivial.  Let `T` be a set of contacts of `z`,
and write `T = {t₁ < ⋯ < t_k}`.  In the family `f'` the path at `p` is `z t₁ f(t₁)`, the path at
`(t_m, ε)` is `t_m z t_{m+1} f(t_{m+1})`, and the path at `(t_k, ε)` is `t_k z`.  The path at `s` ends
where the path of `f` at `π s` ends, where `π` does not depend on `f`, and in addition to the edges of `f` every edge `z t` is used
twice. -/
theorem exists_sweep {G : SimpleGraph V} {ρ : V → ℤ} {K : Finset V} {z : V} {ε : Bool} {p : Start V}
    (hz : z ∉ K) (hp : p.1 = z) (hρ : Set.InjOn ρ K)
    (T : Finset V) (hTK : T ⊆ K) (hT : ∀ t ∈ T, G.Adj t z) :
    ∃ π, ∀ f : Start V → List V,
      (∀ u ∈ K, Arm G (fun y => y ∈ K ∧ ρ u < ρ y) u (f (u, ε))) → f p = [z] →
      ∃ f', IsSweep G ρ K z ε p f T f' π := by
  induction T using Finset.induction_on_min_value ρ with
  | empty =>
    exact ⟨1, fun f hf hfp => ⟨f, fun _ _ _ => ⟨rfl, rfl⟩, fun _ => rfl, fun u hu => (hf u hu).imp fun _ => Or.inr,
      hfp ▸ Arm.trivial _ _ _, by simp, by simp⟩⟩
  | insert t T ht hmin ih =>
    obtain ⟨π₁, ih⟩ := ih (fun x hx => hTK (Finset.mem_insert_of_mem hx))
      fun x hx => hT x (Finset.mem_insert_of_mem hx)
    refine ⟨(Equiv.swap p (t, ε)).trans π₁, fun f hf hfp => ?_⟩
    obtain ⟨f₁, H⟩ := ih f hf hfp
    have htK : t ∈ K := hTK (Finset.mem_insert_self _ _)
    have htz : G.Adj t z := hT t (Finset.mem_insert_self _ _)
    have hpt : ((t, ε) : Start V) ≠ p := fun e => hz (by rw [← hp, ← e]; exact htK)
    obtain ⟨e1, e2⟩ := H.same (t, ε) hpt fun _ => ht
    have hlt : ∀ x ∈ T, ρ t < ρ x := fun x hx => lt_of_le_of_ne (hmin x hx) fun e =>
      ht (hρ htK (hTK (Finset.mem_insert_of_mem hx)) e ▸ hx)
    let f₂ : Start V → List V := fun s =>
      if s = p then z :: f₁ (t, ε) else if s = (t, ε) then t :: f₁ p else f₁ s
    have g1 : f₂ p = z :: f₁ (t, ε) := ite_eq_left rfl
    have g2 : f₂ (t, ε) = t :: f₁ p := (ite_eq_right hpt).trans (ite_eq_left rfl)
    have g3 : ∀ s, s ≠ p → s ≠ (t, ε) → f₂ s = f₁ s := fun s h1 h2 =>
      (ite_eq_right h1).trans (ite_eq_right h2)
    have hat := hf t htK
    rw [← e1] at hat
    have hlast : ∀ (x : V) {l : List V}, l ≠ [] → (x :: l).getLast? = l.getLast? := fun x l hl => by
      cases l with
      | nil => exact absurd rfl hl
      | cons => simp
    refine ⟨f₂, fun s h1 h2 => ?_, fun s => ?_, fun u hu => ?_, ?_,
      fun S hS hS' a b => ?_, fun x hx hx' => ?_⟩
    · have h3 : s ≠ (t, ε) := fun e => h2 (by rw [e]) (by rw [e]; exact Finset.mem_insert_self _ _)
      obtain ⟨h4, h5⟩ := H.same s h1 fun h h' => h2 h (Finset.mem_insert_of_mem h')
      exact ⟨(g3 s h1 h3).trans h4, by
        rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne h1 h3, h5]⟩
    · rw [Equiv.trans_apply]
      by_cases h1 : s = p
      · rw [h1, Equiv.swap_apply_left, g1, hlast _ hat.ne_nil]; exact H.last _
      by_cases h2 : s = (t, ε)
      · rw [h2, Equiv.swap_apply_right, g2, hlast _ H.dep.ne_nil]; exact H.last _
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2, g3 s h1 h2]; exact H.last _
    · by_cases hut : u = t
      · subst hut
        rw [g2]
        refine H.dep.cons htz (fun h => ?_) (Or.inl rfl) fun y _ hy => Or.inr ⟨hy.1, ?_⟩
        · rcases H.dep.mem h with rfl | ⟨-, x, hx, hx'⟩
          · exact hz htK
          · exact absurd (hlt x hx) (not_lt.2 hx')
        · obtain ⟨-, x, hx, hx'⟩ := hy
          exact (hlt x hx).trans_le hx'
      · rw [g3 (u, ε) (fun e => hz (by rw [← hp, ← e]; exact hu)) fun e => hut (congrArg Prod.fst e)]
        exact H.arm u hu
    · rw [g1]
      refine hat.cons htz.symm (fun h => ?_) ⟨htK, t, Finset.mem_insert_self _ _, le_rfl⟩
        fun y _ hy => ⟨hy.1, t, Finset.mem_insert_self _ _, hy.2.le⟩
      rcases hat.mem h with rfl | h
      · exact hz htK
      · exact hz h.1
    · have hSp := H.edge S hS (fun x hx => hS' x (Finset.mem_insert_of_mem hx)) a b
      have hSt := hS' t (Finset.mem_insert_self _ _)
      have key : ∀ s, ec (f₂ s) a b + (if s = p then ec (f₁ p) a b else 0) +
          (if s = (t, ε) then ec (f₁ (t, ε)) a b else 0) = ec (f₁ s) a b +
          (if s = p then ec [t, z] a b + ec (f₁ (t, ε)) a b else 0) +
          (if s = (t, ε) then ec [t, z] a b + ec (f₁ p) a b else 0) := by
        intro s
        have h0 : ec [z, t] a b = ec [t, z] a b := by rw [ec_pair, ec_pair, Sym2.eq_swap]
        by_cases h1 : s = p
        · subst h1
          rw [g1, ec_cons hat.head, h0]
          simp only [hpt.symm, ite_true, ite_false]; omega
        by_cases h2 : s = (t, ε)
        · subst h2
          rw [g2, ec_cons H.dep.head]
          simp only [hpt, ite_true, ite_false]; omega
        · rw [g3 s h1 h2]; simp only [h1, h2, ite_false]
      have := Finset.sum_congr (rfl : S = S) fun s _ => key s
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', hS, hSt, ite_true] at this
      rw [Finset.sum_insert ht]
      omega
    · rcases Finset.mem_insert.1 hx with rfl | hx
      · -- `x` is the only contact
        have hT0 : T = ∅ := by
          refine Finset.eq_empty_of_forall_notMem fun y hy => ?_
          exact absurd (hlt y hy) (not_lt.2 (hx' y (Finset.mem_insert_of_mem hy)))
        have h3 : f₁ p = [z] := by
          have h4 := H.dep.eq_cons
          rcases h5 : (f₁ p).tail with _ | ⟨y, l⟩
          · rw [h4, h5]
          · obtain ⟨-, x, hx, -⟩ := H.dep.2.2.2 y (by rw [h5]; exact List.mem_cons_self)
            rw [hT0] at hx; simp at hx
        refine ⟨by rw [g2, h3], ?_⟩
        rw [Equiv.trans_apply, Equiv.swap_apply_right]
        have hs := H.same
        subst hT0
        -- the permutation fixes everything else, hence also `p`
        by_contra h6
        have h7 := (hs (π₁ p) h6 (by simp)).2
        exact h6 (π₁.injective h7)
      · have hxt : x ≠ t := fun e => ht (e ▸ hx)
        obtain ⟨h3, h4⟩ := H.top x hx fun y hy => hx' y (Finset.mem_insert_of_mem hy)
        have h5 : ((x, ε) : Start V) ≠ p := fun e =>
          hz (by rw [← hp, ← e]; exact hTK (Finset.mem_insert_of_mem hx))
        have h6 : ((x, ε) : Start V) ≠ (t, ε) := fun e => hxt (congrArg Prod.fst e)
        exact ⟨(g3 _ h5 h6).trans h3, by
          rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne h5 h6, h4]⟩

namespace IsSweep

variable {G : SimpleGraph V} {ρ : V → ℤ} {K T : Finset V} {z : V} {ε : Bool} {p : Start V}
  {f f' : Start V → List V} {π : Equiv.Perm (Start V)}

/-- The renaming of the starts preserves every set of starts that contains `p` and the starts of the
contacts. -/
theorem mem_iff (H : IsSweep G ρ K z ε p f T f' π) {S : Finset (Start V)} (hp : p ∈ S)
    (hT : ∀ t ∈ T, (t, ε) ∈ S) (s : Start V) : π s ∈ S ↔ s ∈ S := by
  have h1 : ∀ s, s ∉ S → π s = s := fun s hs => (H.same s (fun e => hs (e ▸ hp)) fun h h' => hs (by
    have := hT _ h'; rwa [← h] at this)).2
  constructor
  · intro h
    by_contra hs
    exact hs (h1 s hs ▸ h)
  · intro h
    by_contra hs
    have := π.injective (h1 _ hs)
    rw [this] at hs
    exact hs h

theorem sum_last (H : IsSweep G ρ K z ε p f T f' π) {S : Finset (Start V)} (hp : p ∈ S)
    (hT : ∀ t ∈ T, (t, ε) ∈ S) (y : V) : ∑ s ∈ S, lc (f' s) y = ∑ s ∈ S, lc (f s) y := by
  refine Finset.sum_equiv π (fun s => (H.mem_iff hp hT s).symm) fun s _ => ?_
  exact lc_congr (H.last s)

end IsSweep

end Sweep

end Eppdc.Relay
