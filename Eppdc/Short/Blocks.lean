module

public import Eppdc.Short.System
public import Eppdc.Short.Conn

/-!
# Independent blocks (Definition `A2:block`, Lemma `A2:blocks`)

A block is given by the list of its options; an option is a list of words with their starts.  The
field `links` lists pairs of vertices that are connected by exchanges at every option; they
generate the sets `U` of vertices that the block connects.

* `okBlock m B`: the decidable conditions of Definition `A2:block`: all options consist of words
  that satisfy the sign conditions, have the same starts, the same inventory and the same numbers
  of words ending at every vertex, and the exchanges connect the pairs in `links` at every option.
* `Choice Bs L`: the family `L` is a member of the product of the blocks `Bs`.
* `Fits m adj Bs`: the hypotheses (i) and (ii) of Lemma `A2:blocks`.
* `Fits.isSystem`, `Fits.flexibleSet`: Lemma `A2:blocks`.
* `Fits.exists_closes`: the form relative to an exterior matching (`A2:reduce`).
-/

@[expose] public section

namespace Eppdc.Short

open Relation

/-- A block: its options, and pairs of vertices that it connects at every option. -/
structure Block where
  /-- the options; every option lists its words with their starts -/
  opts : List (List Entry)
  /-- pairs of vertices connected by exchanges at every option -/
  links : List (ℕ × ℕ)

/-- If `o'` arises from `o` by an exchange between `u` and `w`, then this is `some (u, w)`. -/
def exchOf (o o' : List Entry) : Option (ℕ × ℕ) :=
  match (o.zip o').filter fun p => !(last p.1.2 == last p.2.2) with
  | [p, q] => if last p.2.2 == last q.1.2 && last q.2.2 == last p.1.2
      then some (last p.1.2, last p.2.2) else none
  | _ => none

/-- Add the other end of a pair if one end belongs to the list. -/
def grow (T : List ℕ) (e : ℕ × ℕ) : List ℕ :=
  if T.elem e.1 then (if T.elem e.2 then T else e.2 :: T)
  else if T.elem e.2 then e.1 :: T else T

/-- Repeat `grow` for all pairs `n` times. -/
def spread (es : List (ℕ × ℕ)) : ℕ → List ℕ → List ℕ
  | 0, T => T
  | n + 1, T => spread es n (es.foldl grow T)

/-- The pairs in `es` connect `u` with `w`. -/
def linkedB (es : List (ℕ × ℕ)) (u w : ℕ) : Bool := (spread es es.length [u]).elem w

/-- The common code of the options of a block. -/
def Block.code (B : Block) : ℕ := codeL (B.opts.headD [])

/-- The number of starts of a block. -/
def Block.size (B : Block) : ℕ := (B.opts.headD []).length

/-- The conditions of Definition `A2:block`. -/
def okBlock (m : ℕ) (B : Block) : Bool :=
  !B.opts.isEmpty && B.opts.all fun o =>
    o.all (okEntry m) && codeL o == B.code && o.map Prod.fst == (B.opts.headD []).map Prod.fst &&
      B.links.all fun e => linkedB (B.opts.filterMap (exchOf o)) e.1 e.2

/-- The blocks satisfy the hypotheses (i) and (ii) of Lemma `A2:blocks` for the graph given by
`adj` on `{0, …, m}`, and their sets of starts partition the set of all starts. -/
def fitsB (m : ℕ) (adj : ℕ → ℕ → Bool) (Bs : List Block) : Bool :=
  Nat.ble m 11 && Bs.all (okBlock m) && Nat.ble (Bs.map Block.size).sum 24 &&
    (Bs.map Block.code).sum == target m adj

/-- The pairs connected by the blocks connect all vertices. -/
def linkB (m : ℕ) (Bs : List Block) : Bool :=
  (List.range (m + 1)).all (linkedB (Bs.flatMap Block.links) 0)

/-- `os` chooses one option in every block. -/
def Choice (Bs : List Block) (os : List (List Entry)) : Prop :=
  List.Forall₂ (fun B o => o ∈ B.opts) Bs os

/-- The product of the blocks (Definition `A2:block`). -/
def product (Bs : List Block) : Set (List Entry) := {L | ∃ os, Choice Bs os ∧ os.flatten = L}

/-- The systems given by the product of the blocks. -/
def productFam (m : ℕ) (Bs : List Block) : Set (Start (Fin (m + 1)) → List (Fin (m + 1))) :=
  fam m '' product Bs

/-! ### Connections -/

theorem rtg_symm {α : Type*} {R : α → α → Prop} (hs : ∀ a b, R a b → R b a) {a b : α}
    (h : ReflTransGen R a b) : ReflTransGen R b a := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ h ih => exact ReflTransGen.head (hs _ _ h) ih

theorem spread_sound {R : ℕ → ℕ → Prop} (hs : ∀ a b, R a b → R b a) {es : List (ℕ × ℕ)}
    (hes : ∀ e ∈ es, ReflTransGen R e.1 e.2) {u : ℕ} :
    ∀ n T, (∀ v ∈ T, ReflTransGen R u v) → ∀ v ∈ spread es n T, ReflTransGen R u v := by
  have hs' : ∀ a b, ReflTransGen R a b → ReflTransGen R b a :=
    fun a b h => rtg_symm hs h
  have hfold : ∀ (l : List (ℕ × ℕ)), (∀ e ∈ l, ReflTransGen R e.1 e.2) → ∀ T,
      (∀ v ∈ T, ReflTransGen R u v) → ∀ v ∈ l.foldl grow T, ReflTransGen R u v := by
    intro l
    induction l with
    | nil => intro _ T hT; exact hT
    | cons e l ih =>
      intro hl T hT
      refine ih (fun e he => hl e (List.mem_cons_of_mem _ he)) _ ?_
      have he := hl e List.mem_cons_self
      unfold grow
      split_ifs with h1 h2 h2
      · exact hT
      · intro v hv
        rcases List.mem_cons.1 hv with rfl | hv
        · exact (hT _ (by simpa using h1)).trans he
        · exact hT v hv
      · intro v hv
        rcases List.mem_cons.1 hv with rfl | hv
        · exact (hT _ (by simpa using h2)).trans (hs' _ _ he)
        · exact hT v hv
      · exact hT
  intro n
  induction n with
  | zero => intro T hT; exact hT
  | succ n ih => intro T hT; exact ih _ (hfold es hes T hT)

theorem linkedB_sound {R : ℕ → ℕ → Prop} (hs : ∀ a b, R a b → R b a) {es : List (ℕ × ℕ)}
    (hes : ∀ e ∈ es, ReflTransGen R e.1 e.2) {u w : ℕ} (h : linkedB es u w = true) :
    ReflTransGen R u w := by
  refine spread_sound hs hes es.length [u] ?_ w (by simpa [linkedB] using h)
  intro v hv
  rw [List.mem_singleton.1 hv]

/-! ### Exchanges between options -/

theorem exchOf_spec {o o' : List Entry} (hk : o.map Prod.fst = o'.map Prod.fst) {u w : ℕ}
    (h : exchOf o o' = some (u, w)) : u ≠ w ∧
      ∃ x ∈ o, ∃ x' ∈ o', ∃ y ∈ o, ∃ y' ∈ o', x'.1 = x.1 ∧ y'.1 = y.1 ∧
        last x.2 = u ∧ last x'.2 = w ∧ last y.2 = w ∧ last y'.2 = u ∧
        ∀ z ∈ o, z.1 ≠ x.1 → z.1 ≠ y.1 → ∃ z' ∈ o', z'.1 = z.1 ∧ last z'.2 = last z.2 := by
  have hzip : ∀ (o o' : List Entry), o.map Prod.fst = o'.map Prod.fst →
      (∀ p ∈ o.zip o', p.2.1 = p.1.1) ∧ ∀ z ∈ o, ∃ z', (z, z') ∈ o.zip o' := by
    intro o
    induction o with
    | nil => intro o' _; simp
    | cons a o ih =>
      intro o' h
      cases o' with
      | nil => simp at h
      | cons b o' =>
        rw [List.map_cons, List.map_cons, List.cons.injEq] at h
        obtain ⟨h1, h2⟩ := ih o' h.2
        refine ⟨?_, ?_⟩
        · intro p hp
          rcases List.mem_cons.1 hp with rfl | hp
          · exact h.1.symm
          · exact h1 p hp
        · intro z hz
          rcases List.mem_cons.1 hz with rfl | hz
          · exact ⟨b, by simp⟩
          · obtain ⟨z', hz'⟩ := h2 z hz
            exact ⟨z', List.mem_cons_of_mem _ hz'⟩
  obtain ⟨h1, h2⟩ := hzip o o' hk
  unfold exchOf at h
  split at h
  · rename_i p q hf
    split_ifs at h with hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    simp only [Option.some_inj, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hmem : ∀ r, r ∈ [p, q] ↔ r ∈ o.zip o' ∧ last r.1.2 ≠ last r.2.2 := by
      intro r; rw [← hf]; simp
    obtain ⟨hp, hp'⟩ := (hmem p).1 (by simp)
    obtain ⟨hq, -⟩ := (hmem q).1 (by simp)
    refine ⟨hp', p.1, (List.of_mem_zip hp).1, p.2, (List.of_mem_zip hp).2, q.1,
      (List.of_mem_zip hq).1, q.2, (List.of_mem_zip hq).2, h1 p hp, h1 q hq, rfl, rfl, hc.1.symm,
      hc.2, ?_⟩
    intro z hz hzp hzq
    obtain ⟨z', hz'⟩ := h2 z hz
    refine ⟨z', (List.of_mem_zip hz').2, h1 _ hz', ?_⟩
    by_contra hne
    have := (hmem (z, z')).2 ⟨hz', fun e => hne e.symm⟩
    rcases List.mem_cons.1 this with e | e
    · exact hzp (by rw [← e])
    · exact hzq (by rw [← List.mem_singleton.1 e])
  · exact absurd h (by simp)

theorem okBlock_spec {m : ℕ} {B : Block} (h : okBlock m B = true) :
    B.opts ≠ [] ∧ ∀ o ∈ B.opts, (∀ x ∈ o, okEntry m x = true) ∧ codeL o = B.code ∧
      o.length = B.size ∧ (∀ o' ∈ B.opts, o.map Prod.fst = o'.map Prod.fst) ∧
      ∀ e ∈ B.links, linkedB (B.opts.filterMap (exchOf o)) e.1 e.2 = true := by
  simp only [okBlock, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true, beq_iff_eq] at h
  obtain ⟨h0, h⟩ := h
  refine ⟨h0, fun o ho => ?_⟩
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h o ho
  refine ⟨h1, h2, ?_, fun o' ho' => h3.trans (h o' ho').1.2.symm, h4⟩
  simpa [Block.size] using congrArg List.length h3

namespace Choice

variable {Bs : List Block} {os : List (List Entry)}

/-- The option of one block can be replaced. -/
theorem replace (h : Choice Bs os) {B : Block} (hB : B ∈ Bs) :
    ∃ o ∈ B.opts, ∃ os₁ os₂, os = os₁ ++ o :: os₂ ∧
      ∀ o' ∈ B.opts, Choice Bs (os₁ ++ o' :: os₂) := by
  induction h with
  | nil => simp at hB
  | @cons B' o Bs os hd htl ih =>
    by_cases hB' : B ∈ Bs
    · obtain ⟨p, hp, os₁, os₂, rfl, h⟩ := ih hB'
      exact ⟨p, hp, o :: os₁, os₂, rfl, fun o' ho' => List.Forall₂.cons hd (h o' ho')⟩
    · obtain rfl : B = B' := (List.mem_cons.1 hB).resolve_right hB'
      exact ⟨o, hd, [], os, rfl, fun o' ho' => List.Forall₂.cons ho' htl⟩

end Choice

/-- The hypotheses (i) and (ii) of Lemma `A2:blocks`. -/
def Fits (m : ℕ) (adj : ℕ → ℕ → Bool) (Bs : List Block) : Prop := fitsB m adj Bs = true

instance (m : ℕ) (adj : ℕ → ℕ → Bool) (Bs : List Block) : Decidable (Fits m adj Bs) :=
  inferInstanceAs (Decidable (_ = true))

namespace Fits

variable {m : ℕ} {adj : ℕ → ℕ → Bool} {Bs : List Block} {L : List Entry}

theorem isFam (h : Fits m adj Bs) (hL : L ∈ product Bs) : IsFam m adj L := by
  obtain ⟨os, hos, rfl⟩ := hL
  simp only [Fits, fitsB, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have key : (∀ x ∈ os.flatten, okEntry m x = true) ∧
      os.flatten.length = (Bs.map Block.size).sum ∧ codeL os.flatten = (Bs.map Block.code).sum := by
    clear h3 h4
    induction hos with
    | nil => simp [codeL]
    | @cons B o Bs os hd _ ih =>
      obtain ⟨i1, i2, i3⟩ := ih fun B hB => h2 B (List.mem_cons_of_mem _ hB)
      obtain ⟨k1, k2, k3, -⟩ := (okBlock_spec (h2 B List.mem_cons_self)).2 o hd
      refine ⟨?_, by simpa [k3] using i2, ?_⟩
      · intro x hx
        rw [List.flatten_cons, List.mem_append] at hx
        exact hx.elim (k1 x) (i1 x)
      · have : ∀ a b : List Entry, codeL (a ++ b) = codeL a + codeL b := by simp [codeL]
        rw [List.flatten_cons, this, k2, i3]; simp
  exact ⟨h1, key.1, key.2.1 ▸ h3, key.2.2.trans h4⟩

theorem ok (h : Fits m adj Bs) {B : Block} (hB : B ∈ Bs) : okBlock m B = true := by
  simp only [Fits, fitsB, Bool.and_eq_true, List.all_eq_true] at h
  exact h.1.1.2 B hB

theorem nonempty (h : Fits m adj Bs) : (product Bs).Nonempty := by
  have : ∀ Bs : List Block, (∀ B ∈ Bs, okBlock m B = true) → ∃ os, Choice Bs os := by
    intro Bs
    induction Bs with
    | nil => exact fun _ => ⟨[], List.Forall₂.nil⟩
    | cons B Bs ih =>
      intro h
      obtain ⟨os, hos⟩ := ih fun B hB => h B (List.mem_cons_of_mem _ hB)
      obtain ⟨o, ho⟩ := List.exists_mem_of_ne_nil _ (okBlock_spec (h B List.mem_cons_self)).1
      exact ⟨o :: os, List.Forall₂.cons ho hos⟩
  obtain ⟨os, hos⟩ := this Bs fun B => h.ok
  exact ⟨_, os, hos, rfl⟩

/-- **Lemma `A2:blocks`, first assertion**: every member of the product is a system. -/
theorem isSystem (h : Fits m adj Bs) : ∀ σ ∈ productFam m Bs, IsSystem (natOrder m adj) σ := by
  rintro _ ⟨L, hL, rfl⟩
  exact (h.isFam hL).isSystem

/-- An entry of a family determines the terminal vertex at its start. -/
theorem _root_.Eppdc.Short.IsFam.tlab_of_mem (H : IsFam m adj L) {x : Entry} (hx : x ∈ L)
    {s : Start (Fin (m + 1))} (h : x.1 = ((s.1 : ℕ), s.2)) : tlab m L s = last x.2 := by
  rw [tlab, ← h, H.look_eq hx]

theorem _root_.Eppdc.Short.IsFam.exists_start (H : IsFam m adj L) {x : Entry} (hx : x ∈ L) :
    ∃ s : Start (Fin (m + 1)), x.1 = ((s.1 : ℕ), s.2) :=
  ⟨(⟨x.1.1, Nat.lt_succ_of_le (H.fst_le hx)⟩, x.1.2), rfl⟩

/-- The pairs listed in a block are connected by exchanges at every member of the product. -/
theorem linked (h : Fits m adj Bs) (M : PerfMatching (Start (Fin (m + 1)))) {B : Block}
    (hB : B ∈ Bs) {e : ℕ × ℕ} (he : e ∈ B.links) (hL : L ∈ product Bs) :
    ReflTransGen (Linked (product Bs) (tlab m) M L) e.1 e.2 := by
  have H := h.isFam hL
  obtain ⟨os, hos, rfl⟩ := hL
  obtain ⟨o, ho, os₁, os₂, rfl, hrep⟩ := hos.replace hB
  obtain ⟨-, -, -, hk, hl⟩ := (okBlock_spec (h.ok hB)).2 o ho
  refine linkedB_sound (fun a b => Linked.symm) (fun e he => ReflTransGen.single ?_) (hl e he)
  obtain ⟨o', ho', hex⟩ := List.mem_filterMap.1 he
  obtain ⟨u, w⟩ := e
  obtain ⟨huw, x, hx, x', hx', y, hy, y', hy', e1, e2, l1, l2, l3, l4, hrest⟩ :=
    exchOf_spec (hk o' ho') hex
  have hL' : (os₁ ++ o' :: os₂).flatten ∈ product Bs := ⟨_, hrep o' ho', rfl⟩
  have H' := h.isFam hL'
  have hmo : ∀ z ∈ o, z ∈ (os₁ ++ o :: os₂).flatten := fun z hz => by
    simp only [List.flatten_append, List.flatten_cons, List.mem_append]; tauto
  have hmo' : ∀ z ∈ o', z ∈ (os₁ ++ o' :: os₂).flatten := fun z hz => by
    simp only [List.flatten_append, List.flatten_cons, List.mem_append]; tauto
  obtain ⟨a, ha⟩ := H.exists_start (hmo x hx)
  obtain ⟨b, hb⟩ := H.exists_start (hmo y hy)
  have ta := H.tlab_of_mem (hmo x hx) ha
  have tb := H.tlab_of_mem (hmo y hy) hb
  have ta' := H'.tlab_of_mem (hmo' x' hx') (e1.trans ha)
  have tb' := H'.tlab_of_mem (hmo' y' hy') (e2.trans hb)
  refine ⟨a, b, ta.trans l1, tb.trans l3, fun hn => ⟨_, hL', ?_⟩⟩
  refine conn_of_exchange H.paired H'.paired (ta'.trans (l2.trans (tb.trans l3).symm)) ?_ hn
  intro z hza hzb
  have hz := H.mem_look' z
  set r : Entry := (((z.1 : ℕ), z.2), look (os₁ ++ o :: os₂).flatten (z.1, z.2)) with hr
  have hrz : r.1 = ((z.1 : ℕ), z.2) := rfl
  have hinj : ∀ c : Start (Fin (m + 1)), r.1 = ((c.1 : ℕ), c.2) → z = c := by
    intro c hc
    have := Prod.mk.inj (hrz.symm.trans hc)
    exact Prod.ext (Fin.ext this.1) this.2
  rw [H.tlab_of_mem hz hrz]
  have hz' := hz
  simp only [List.flatten_append, List.flatten_cons, List.mem_append] at hz'
  by_cases hro : r ∈ o
  · obtain ⟨z', hz', e3, e4⟩ := hrest r hro (fun e => hza (hinj a (e.trans ha)))
      (fun e => hzb (hinj b (e.trans hb)))
    rw [← e4]
    exact H'.tlab_of_mem (hmo' z' hz') (e3.trans hrz)
  · refine H'.tlab_of_mem ?_ hrz
    simp only [List.flatten_append, List.flatten_cons, List.mem_append]
    tauto

theorem linked_of_linkedB (h : Fits m adj Bs) (M : PerfMatching (Start (Fin (m + 1)))) {u w : ℕ}
    (hl : linkedB (Bs.flatMap Block.links) u w = true) (hL : L ∈ product Bs) :
    ReflTransGen (Linked (product Bs) (tlab m) M L) u w := by
  refine linkedB_sound (fun a b => Linked.symm) (fun e he => ?_) hl
  obtain ⟨B, hB, he⟩ := List.mem_flatMap.1 he
  exact h.linked M hB he hL

end Fits

/-! ### Flexibility -/

/-- Every start of `natOrder m adj` is a port. -/
def portEquiv (m : ℕ) (adj : ℕ → ℕ → Bool) : (natOrder m adj).Port ≃ Start (Fin (m + 1)) where
  toFun s := s.1
  invFun s := ⟨s, Finset.mem_univ _⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `SysCloses` in terms of `Conn`. -/
theorem sysCloses_fam {m : ℕ} {adj : ℕ → ℕ → Bool} {L : List Entry} (H : IsFam m adj L)
    {M : PerfMatching (natOrder m adj).Port}
    (h : ∀ x y, Conn (M.map (portEquiv m adj)) (tlab m L) x y) :
    SysCloses (natOrder m adj) (fam m L) M := by
  have key : ∀ x y, Conn (M.map (portEquiv m adj)) (tlab m L) x y → ReflTransGen
      (fun a b : (natOrder m adj).Port =>
        (fam m L a.1).getLast? = (fam m L b.1).getLast? ∨ b = M.mate a)
      ((portEquiv m adj).symm x) ((portEquiv m adj).symm y) := by
    intro x y hxy
    induction hxy with
    | refl => exact ReflTransGen.refl
    | tail _ hs ih =>
      refine ih.tail ?_
      rcases hs with hs | hs
      · left
        rw [H.fam_getLast?, H.fam_getLast?]
        exact congrArg (fun v => some (Fin.ofNat (m + 1) v)) hs
      · right
        rw [hs]; simp
  intro x y
  simpa using key _ _ (h (portEquiv m adj x) (portEquiv m adj y))

/-- **Lemma `A2:blocks`**: if the pairs connected by the blocks link all vertices, then the
product of the blocks is a flexible set of systems. -/
theorem Fits.flexibleSet {m : ℕ} {adj : ℕ → ℕ → Bool} {Bs : List Block} (h : Fits m adj Bs)
    (hl : linkB m Bs = true) : FlexibleSet (natOrder m adj) (productFam m Bs) := by
  refine ⟨h.isSystem, fun M => ?_⟩
  obtain ⟨L, hL, hc⟩ := exists_conn_of_linked (t := tlab m) (M := M.map (portEquiv m adj))
    h.nonempty fun L hL x y => by
      have H := h.isFam hL
      simp only [linkB, List.all_eq_true, List.mem_range] at hl
      have k := fun s => h.linked_of_linkedB (M.map (portEquiv m adj))
        (hl _ (Nat.lt_succ_of_le (H.tlab_le s))) hL
      exact (rtg_symm (fun _ _ => Linked.symm) (k x)).trans (k y)
  exact ⟨_, ⟨L, hL, rfl⟩, sysCloses_fam (h.isFam hL) hc⟩

/-- A graph on `{0, …, m}` whose natural order is flexible, by a set of systems. -/
theorem isFlexible_of_flexibleSet {V : Type*} [DecidableEq V] {D : OGraph V}
    {𝔖 : Set (Start V → List V)} (h : FlexibleSet D 𝔖) : IsFlexible D := fun M => by
  obtain ⟨σ, hσ, hc⟩ := h.2 M
  exact ⟨σ, h.1 σ hσ, hc⟩

/-- **Lemma `A2:blocks`**, flexibility of the natural order. -/
theorem Fits.isFlexible {m : ℕ} {adj : ℕ → ℕ → Bool} {Bs : List Block} (h : Fits m adj Bs)
    (hl : linkB m Bs = true) : IsFlexible (natOrder m adj) :=
  isFlexible_of_flexibleSet (h.flexibleSet hl)

/-- **Lemma `A2:reduce`**: the set of systems may depend on the exterior matching.  It suffices
that every perfect matching of the starts is closed by a member of some product of blocks. -/
theorem isFlexible_of_exists {m : ℕ} {adj : ℕ → ℕ → Bool}
    (h : ∀ M : PerfMatching (Start (Fin (m + 1))),
      ∃ L, IsFam m adj L ∧ ∀ x y, Conn M (tlab m L) x y) : IsFlexible (natOrder m adj) := by
  intro M
  obtain ⟨L, H, hc⟩ := h (M.map (portEquiv m adj))
  exact ⟨_, H.isSystem, sysCloses_fam H hc⟩

end Eppdc.Short
