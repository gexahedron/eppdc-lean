module

public import Eppdc.Sweep.Assemble

/-!
# The words of Lemma `cuts:sweep`

The option `A` of the paper is `opt = true` and the option `B` is `opt = false`.

* `Setup E v x j J N U opt`: the graph `v, J, x`; `U` is the set of the contacts of `v` other than
  `j`; `N` is the set of the contacts of `x` that are passed by the positive arms: all contacts of
  `x` in option `A` and all contacts other than `j` in option `B`.  With this convention the chain
  of positive arms has the same description in both options.
* `Idx`: names for the starts of `v, J, x`.  The positive arms that pass through `x` are named by
  the contact that they feed (`chain (some t)`), or by `chain none` if they stop at `x`.
* `JIdx`: names for the starts of `J`.
* `Choice`: the source `p a` of the word that feeds `a`, and the bijection `ρ` with `cuts:row`.
* `word`, `first`: the words `Φ` and their first parts; `own`: the word that contains a given arm of
  the system on `J`.
-/

@[expose] public section

namespace Eppdc.Sweep

open Eppdc SimpleGraph PerfMatching Joining Branch

universe u

variable {V : Type u}

/-- The situation of Lemma `cuts:sweep`, for one of the two options. -/
structure Setup (E : OGraph V) (v x j : V) (J N U : Finset V) (opt : Bool) : Prop where
  verts : ∀ y, y ∈ E.verts ↔ y = v ∨ y = x ∨ y ∈ J
  v_notMem : v ∉ J
  x_notMem : x ∉ J
  v_ne_x : v ≠ x
  v_lt : ∀ y ∈ J, E.rank v < E.rank y
  lt_x : ∀ y ∈ J, E.rank y < E.rank x
  j_mem : j ∈ J
  le_j : ∀ y ∈ J, E.rank y ≤ E.rank j
  adj_vx : E.graph.Adj v x
  adj_vj : E.graph.Adj v j
  adj_xj : E.graph.Adj x j
  mem_U : ∀ y, y ∈ U ↔ y ∈ J ∧ y ≠ j ∧ E.graph.Adj v y
  mem_N : ∀ y, y ∈ N ↔ y ∈ J ∧ E.graph.Adj x y ∧ (opt = true ∨ y ≠ j)

/-- The starts of `J` that keep their arms and their names. -/
abbrev Kept (J N U : Finset V) (j : V) : Type u :=
  {s : Start V // s.1 ∈ J ∧ (s.2 = true → s.1 ∉ N) ∧ (s.2 = false → s.1 ∉ U ∧ s.1 ≠ j)}

/-- Names for the starts of `v, J, x`. -/
inductive Idx (J N U : Finset V) (j : V) : Type u
  /-- the positive arm through `x` that feeds the given contact or stops at `x` -/
  | chain (a : Option {t // t ∈ N})
  /-- the sources `u⁻`, `x⁻` (`inr true`) and `j⁻` (`inr false`) -/
  | row (b : {u // u ∈ U} ⊕ Bool)
  /-- the port `G` -/
  | g
  /-- the start `x⁺` -/
  | xp
  /-- the other starts of `J` -/
  | kept (k : Kept J N U j)

/-- Names for the starts of `J`. -/
inductive JIdx (J N U : Finset V) (j : V) : Type u
  /-- the start `t⁺` of a contact `t ∈ N` -/
  | cn (t : {t // t ∈ N})
  /-- the start `u⁻` of a contact `u ∈ U` -/
  | cu (u : {u // u ∈ U})
  /-- the start `j⁻` -/
  | cg
  /-- the other starts of `J` -/
  | ck (k : Kept J N U j)

/-- The choices in the construction: the word that feeds the contact `a` through `x`, or that stops
at `x` if `a = none`, begins at `p a`, where `none` stands for the port `F`; and `ρ` maps the sources
to the targets, where `inr ((), b)` are the two copies of the stop at `v`. -/
structure Choice (E : OGraph V) (N U : Finset V) where
  /-- the feeding start -/
  p : Option {t // t ∈ N} ≃ Option {t // t ∈ N}
  /-- the assignment of the sources -/
  ρ : {u // u ∈ U} ⊕ Bool ≃ {u // u ∈ U} ⊕ (Unit × Bool)
  p_lt : ∀ t t', p (some t) = some t' → E.rank t'.1 < E.rank t.1
  /-- the condition `cuts:row` -/
  ρ_lt : ∀ u m, ρ (Sum.inl u) = Sum.inl m → E.rank m.1 < E.rank u.1

section Words

variable {E : OGraph V} {v x j : V} {J N U : Finset V} {opt : Bool}

/-- The vertex of a feeding start of the chain. -/
def hd (v : V) {N : Finset V} (a : Option {t // t ∈ N}) : V := a.elim v Subtype.val

@[simp] theorem hd_none : hd v (none : Option {t // t ∈ N}) = v := rfl

@[simp] theorem hd_some (t : {t // t ∈ N}) : hd v (some t) = t.1 := rfl

/-- The start of `v, J, x` with a given name. -/
def startOf (v x : V) (c : Choice E N U) : Idx J N U j → Start V
  | .chain a => (hd v (c.p a), true)
  | .row (Sum.inl u) => (u.1, false)
  | .row (Sum.inr true) => (x, false)
  | .row (Sum.inr false) => (j, false)
  | .g => (v, false)
  | .xp => (x, true)
  | .kept k => k.1

/-- The start of `J` with a given name. -/
def jstart : JIdx J N U j → Start V
  | .cn t => (t.1, true)
  | .cu u => (u.1, false)
  | .cg => (j, false)
  | .ck k => k.1

/-- The initial segments `Q_b` of the sources. -/
def Q (v x j : V) (opt : Bool) {U : Finset V} : {u // u ∈ U} ⊕ Bool → List V
  | Sum.inl u => [u.1, v]
  | Sum.inr true => if opt then [x, v] else [x, j, v]
  | Sum.inr false => [j, v]

/-- The words up to the vertex that they feed. -/
def first (v x : V) (opt : Bool) (c : Choice E N U) : Idx J N U j → List V
  | .chain a => hd v (c.p a) :: x :: a.elim [] fun t => [t.1]
  | .row b => Q v x j opt b ++ Sum.elim (fun u => [u.1]) (fun _ => []) (c.ρ b)
  | .g => v :: if opt then [j] else [x, j]
  | .xp => [x]
  | .kept k => [k.1.1]

/-- The words `Φ` of the paper. -/
def word (v x : V) (opt : Bool) (c : Choice E N U) (σ : Start V → List V) : Idx J N U j → List V
  | .chain a => hd v (c.p a) :: x :: a.elim [] fun t => σ (t.1, true)
  | .row b => Q v x j opt b ++ Sum.elim (fun u => σ (u.1, false)) (fun _ => []) (c.ρ b)
  | .g => v :: if opt then σ (j, false) else x :: σ (j, false)
  | .xp => [x]
  | .kept k => σ k.1

/-- The word that contains the arm of the system on `J` with a given name. -/
def own (c : Choice E N U) : JIdx J N U j → Idx J N U j
  | .cn t => .chain (some t)
  | .cu u => .row (c.ρ.symm (Sum.inl u))
  | .cg => .g
  | .ck k => .kept k

theorem own_injective (c : Choice E N U) : Function.Injective (own (J := J) (j := j) c) := by
  rintro (t | u | _ | k) (t' | u' | _ | k') h <;> simp_all [own]

/-- A name does not belong to an arm of the system on `J` exactly if its word stops at `x` or at
`v`. -/
theorem own_cases (c : Choice E N U) (i : Idx J N U j) : (∃ k, own c k = i) ∨ i = .chain none ∨
    i = .xp ∨ ∃ b, i = .row (c.ρ.symm (Sum.inr ((), b))) := by
  rcases i with (_ | t) | b | _ | _ | k
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl ⟨.cn t, rfl⟩
  · rcases h : c.ρ b with u | ⟨⟨⟩, b'⟩
    · exact Or.inl ⟨.cu u, by simp [own, ← h]⟩
    · exact Or.inr (Or.inr (Or.inr ⟨b', by simp [← h]⟩))
  · exact Or.inl ⟨.cg, rfl⟩
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inl ⟨.ck k, rfl⟩

end Words

namespace Setup

variable {E : OGraph V} {v x j : V} {J N U : Finset V} {opt : Bool}

section Basic

variable (S : Setup E v x j J N U opt)
include S

theorem ne_v {y : V} (h : y ∈ J) : y ≠ v := fun e => S.v_notMem (e ▸ h)

theorem ne_x {y : V} (h : y ∈ J) : y ≠ x := fun e => S.x_notMem (e ▸ h)

theorem N_sub {y : V} (h : y ∈ N) : y ∈ J := ((S.mem_N y).1 h).1

theorem U_sub {y : V} (h : y ∈ U) : y ∈ J := ((S.mem_U y).1 h).1

theorem U_ne {y : V} (h : y ∈ U) : y ≠ j := ((S.mem_U y).1 h).2.1

theorem U_lt {y : V} (h : y ∈ U) : E.rank y < E.rank j :=
  lt_of_le_of_ne (S.le_j y (S.U_sub h)) (rank_ne ((S.verts y).2 (Or.inr (Or.inr (S.U_sub h))))
    ((S.verts j).2 (Or.inr (Or.inr S.j_mem))) (S.U_ne h))

theorem v_mem : v ∈ E.verts := (S.verts v).2 (Or.inl rfl)

theorem x_mem : x ∈ E.verts := (S.verts x).2 (Or.inr (Or.inl rfl))

theorem J_mem {y : V} (h : y ∈ J) : y ∈ E.verts := (S.verts y).2 (Or.inr (Or.inr h))

theorem J_sub : J ⊆ E.verts := fun _ => S.J_mem

theorem v_lt_x : E.rank v < E.rank x := (S.v_lt j S.j_mem).trans (S.lt_x j S.j_mem)

/-! ### Names -/

theorem jstart_mem (k : JIdx J N U j) : (jstart k).1 ∈ J := by
  rcases k with t | u | _ | k
  · exact S.N_sub t.2
  · exact S.U_sub u.2
  · exact S.j_mem
  · exact k.2.1

theorem jstart_injective : Function.Injective (jstart : JIdx J N U j → Start V) := by
  rintro (⟨t, ht⟩ | ⟨u, hu⟩ | _ | ⟨⟨k, b⟩, h1, h2, h3⟩)
    (⟨t', ht'⟩ | ⟨u', hu'⟩ | _ | ⟨⟨k', b'⟩, h1', h2', h3'⟩) h <;>
    simp only [jstart, Prod.mk.injEq] at h <;> obtain ⟨rfl, h⟩ := h
  all_goals first
    | rfl
    | (cases h; done)
    | (subst h; first
        | rfl
        | exact absurd ht (h2' rfl)
        | exact absurd ht' (h2 rfl)
        | exact absurd hu (h3' rfl).1
        | exact absurd hu' (h3 rfl).1
        | exact absurd rfl (h3' rfl).2
        | exact absurd rfl (h3 rfl).2)
    | exact absurd rfl (S.U_ne hu)
    | exact absurd rfl (S.U_ne hu')

omit S in
theorem jstart_surjective (s : Start V) (hs : s.1 ∈ J) : ∃ k : JIdx J N U j, jstart k = s := by
  classical
  obtain ⟨y, _ | _⟩ := s
  · by_cases h1 : y = j
    · exact ⟨.cg, by rw [h1]; rfl⟩
    · by_cases h2 : y ∈ U
      · exact ⟨.cu ⟨y, h2⟩, rfl⟩
      · exact ⟨.ck ⟨(y, false), hs, by simp, fun _ => ⟨h2, h1⟩⟩, rfl⟩
  · by_cases h2 : y ∈ N
    · exact ⟨.cn ⟨y, h2⟩, rfl⟩
    · exact ⟨.ck ⟨(y, true), hs, fun _ => h2, by simp⟩, rfl⟩

theorem startOf_mem (c : Choice E N U) (i : Idx J N U j) : (startOf v x c i).1 ∈ E.verts := by
  rcases i with a | (u | _ | _) | _ | _ | k
  · change hd v (c.p a) ∈ E.verts
    rcases c.p a with _ | t
    · exact S.v_mem
    · exact S.J_mem (S.N_sub t.2)
  · exact S.J_mem (S.U_sub u.2)
  · exact S.J_mem S.j_mem
  · exact S.x_mem
  · exact S.v_mem
  · exact S.x_mem
  · exact S.J_mem k.2.1

theorem startOf_injective (c : Choice E N U) :
    Function.Injective (startOf v x c : Idx J N U j → Start V) := by
  have h0 : ∀ a a' : Option {t // t ∈ N}, hd v a = hd v a' → a = a' := by
    rintro (_ | t) (_ | t') h
    · rfl
    · exact absurd h.symm (S.ne_v (S.N_sub t'.2))
    · exact absurd h (S.ne_v (S.N_sub t.2))
    · exact congrArg some (Subtype.ext h)
  have h1 : ∀ a : Option {t // t ∈ N}, hd v a ≠ x := by
    rintro (_ | t)
    · exact S.v_ne_x
    · exact S.ne_x (S.N_sub t.2)
  have h2 : ∀ (a : Option {t // t ∈ N}) (k : Kept J N U j), (hd v a, true) ≠ k.1 := by
    rintro (_ | t) k h
    · exact S.ne_v k.2.1 (by rw [← h]; rfl)
    · exact k.2.2.1 (by rw [← h]) (by rw [← h]; exact t.2)
  have hvj := S.ne_v S.j_mem
  have hxj := S.ne_x S.j_mem
  have hvx := S.v_ne_x
  have h3 : ∀ k : Kept J N U j, k.1.1 ≠ x := fun k => S.ne_x k.2.1
  have h4 : ∀ k : Kept J N U j, k.1.1 ≠ v := fun k => S.ne_v k.2.1
  have h5 : ∀ (k : Kept J N U j) (u : {u // u ∈ U}), k.1 ≠ (u.1, false) := fun k u h =>
    (k.2.2.2 (by rw [h])).1 (by rw [h]; exact u.2)
  have h6 : ∀ k : Kept J N U j, k.1 ≠ (j, false) := fun k h =>
    (k.2.2.2 (by rw [h])).2 (by rw [h])
  rintro (a | (u | _ | _) | _ | _ | k) (a' | (u' | _ | _) | _ | _ | k') h <;>
    simp only [startOf] at h
  all_goals first
    | rfl
    | exact congrArg _ (c.p.injective (h0 _ _ (congrArg Prod.fst h)))
    | exact congrArg Idx.kept (Subtype.ext h)
    | exact absurd h (h2 _ _)
    | exact absurd h.symm (h2 _ _)
    | (cases congrArg Prod.snd h; done)
    | exact congrArg (fun u => Idx.row (Sum.inl u)) (Subtype.ext (congrArg Prod.fst h))
    | exact absurd (congrArg Prod.fst h) (h1 _)
    | exact absurd (congrArg Prod.fst h).symm (h1 _)
    | exact absurd (congrArg Prod.fst h) (h3 _)
    | exact absurd (congrArg Prod.fst h).symm (h3 _)
    | exact absurd (congrArg Prod.fst h) (h4 _)
    | exact absurd (congrArg Prod.fst h).symm (h4 _)
    | exact absurd (congrArg Prod.fst h) (S.U_ne (Subtype.prop _))
    | exact absurd (congrArg Prod.fst h).symm (S.U_ne (Subtype.prop _))
    | exact absurd (congrArg Prod.fst h) (S.ne_x (S.U_sub (Subtype.prop _)))
    | exact absurd (congrArg Prod.fst h).symm (S.ne_x (S.U_sub (Subtype.prop _)))
    | exact absurd (congrArg Prod.fst h) (S.ne_v (S.U_sub (Subtype.prop _)))
    | exact absurd (congrArg Prod.fst h).symm (S.ne_v (S.U_sub (Subtype.prop _)))
    | exact absurd (congrArg Prod.fst h) hvj
    | exact absurd (congrArg Prod.fst h).symm hvj
    | exact absurd (congrArg Prod.fst h) hxj
    | exact absurd (congrArg Prod.fst h).symm hxj
    | exact absurd (congrArg Prod.fst h) hvx
    | exact absurd (congrArg Prod.fst h).symm hvx
    | exact absurd h (h5 _ _)
    | exact absurd h.symm (h5 _ _)
    | exact absurd h (h6 _)
    | exact absurd h.symm (h6 _)

theorem startOf_surjective (c : Choice E N U) (s : Start V) (hs : s.1 ∈ E.verts) :
    ∃ i : Idx J N U j, startOf v x c i = s := by
  obtain ⟨y, b⟩ := s
  rcases (S.verts y).1 hs with rfl | rfl | hy
  · cases b
    · exact ⟨.g, rfl⟩
    · exact ⟨.chain (c.p.symm none), by simp [startOf]⟩
  · cases b
    · exact ⟨.row (Sum.inr true), rfl⟩
    · exact ⟨.xp, rfl⟩
  · obtain ⟨k, hk⟩ := jstart_surjective (y, b) hy
    rcases k with t | u | _ | k
    · exact ⟨.chain (c.p.symm (some t)), by rw [← hk]; simp [startOf, jstart]⟩
    · exact ⟨.row (Sum.inl u), hk⟩
    · exact ⟨.row (Sum.inr false), hk⟩
    · exact ⟨.kept k, hk⟩

end Basic

/-- The names of the starts of `v, J, x`. -/
noncomputable def ports (S : Setup E v x j J N U opt) (c : Choice E N U) : Idx J N U j ≃ E.Port :=
  Equiv.ofBijective (fun i => ⟨startOf v x c i, S.startOf_mem c i⟩)
    ⟨fun _ _ h => S.startOf_injective c (congrArg Subtype.val h), fun s =>
      let ⟨i, hi⟩ := S.startOf_surjective c s.1 s.2; ⟨i, Subtype.ext hi⟩⟩

@[simp] theorem ports_val (S : Setup E v x j J N U opt) (c : Choice E N U) (i : Idx J N U j) :
    (S.ports c i).1 = startOf v x c i := rfl

/-- The names of the starts of `J`. -/
noncomputable def jports (S : Setup E v x j J N U opt) (hJ : J ⊆ E.verts) :
    JIdx J N U j ≃ (E.sub J hJ).Port :=
  Equiv.ofBijective (fun k => ⟨jstart k, S.jstart_mem k⟩)
    ⟨fun _ _ h => S.jstart_injective (congrArg Subtype.val h), fun s =>
      let ⟨i, hi⟩ := jstart_surjective s.1 s.2; ⟨i, Subtype.ext hi⟩⟩

@[simp] theorem jports_val (S : Setup E v x j J N U opt) (hJ : J ⊆ E.verts) (k : JIdx J N U j) :
    (S.jports hJ k).1 = jstart k := rfl

end Setup

end Eppdc.Sweep
