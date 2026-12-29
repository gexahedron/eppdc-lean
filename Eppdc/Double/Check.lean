module

public import Eppdc.Double.Blocks
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.List.Count
public import Mathlib.Data.List.ProdSigma

/-!
# A verified checker for products of blocks that are given by tables

* `mkGraph lo k a`: the ordered graph on `lo, …, lo + k - 1` with its natural order in which `u < w`
  are adjacent if `a u w = true`.
* `Blk`: a block given by a table: the starts, the options and a set of vertices.
* `Blk.ok`, `check`: the finite verifications.
* `flexibleSet_of_check`: a table that passes the check gives a flexible set of systems.
* `strongDouble_of_rows`: the same for a table of rows of a strong double system.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Eppdc.Double

open Eppdc.Joining

/-- The ordered graph on `lo, …, lo + k - 1` with the natural order in which `u < w` are adjacent if
`a u w = true`. -/
def mkGraph (lo k : ℕ) (a : ℕ → ℕ → Bool) : OGraph ℕ where
  graph :=
    { Adj := fun u w => u ≠ w ∧ (lo ≤ u ∧ u < lo + k) ∧ (lo ≤ w ∧ w < lo + k) ∧
        a (min u w) (max u w) = true
      symm := ⟨fun u w h => ⟨h.1.symm, h.2.2.1, h.2.1, by
        rw [min_comm, max_comm]; exact h.2.2.2⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  verts := (List.range' lo k).toFinset
  rank := fun u => (u : ℤ)
  rank_injOn := fun _ _ _ _ h => Int.ofNat.inj h
  adj_mem := fun u w h => by
    simp only [List.mem_toFinset, List.mem_range'_1]
    exact ⟨h.2.1, h.2.2.1⟩

theorem mem_mkGraph {lo k : ℕ} {a : ℕ → ℕ → Bool} {u : ℕ} :
    u ∈ (mkGraph lo k a).verts ↔ lo ≤ u ∧ u < lo + k := by
  change u ∈ (List.range' lo k).toFinset ↔ _
  rw [List.mem_toFinset, List.mem_range'_1]

/-- The pairs of consecutive letters of a word, the smaller letter first. -/
def cods : List ℕ → List (ℕ × ℕ)
  | [] => []
  | a :: l => match l with
    | [] => []
    | b :: _ => (min a b, max a b) :: cods l

theorem ec_eq_count (w : List ℕ) (u v : ℕ) : ec w u v = (cods w).count (min u v, max u v) := by
  induction w with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l =>
      rw [ec_cons_cons, ih]
      change _ = ((min a b, max a b) :: cods (b :: l)).count _
      rw [List.count_cons, add_comm]
      congr 1
      refine if_congr ?_ rfl rfl
      rw [beq_iff_eq, Prod.mk.injEq]
      omega

/-- The list of all edges of `mkGraph lo k a`. -/
def edgeList (lo k : ℕ) (a : ℕ → ℕ → Bool) : List (ℕ × ℕ) :=
  (List.range' lo k ×ˢ List.range' lo k).filter fun p => p.1.blt p.2 && a p.1 p.2

theorem count_edgeList (lo k : ℕ) (a : ℕ → ℕ → Bool) (u v : ℕ)
    [Decidable ((mkGraph lo k a).graph.Adj u v)] :
    (edgeList lo k a).count (min u v, max u v) =
      if (mkGraph lo k a).graph.Adj u v then 1 else 0 := by
  have hn : (edgeList lo k a).Nodup :=
    (List.Nodup.product List.nodup_range' List.nodup_range').filter _
  rw [List.Nodup.count hn]
  refine if_congr ?_ rfl rfl
  simp only [edgeList, List.mem_filter, List.mem_product, List.mem_range'_1, Bool.and_eq_true,
    Nat.blt_eq]
  change _ ↔ u ≠ v ∧ (lo ≤ u ∧ u < lo + k) ∧ (lo ≤ v ∧ v < lo + k) ∧ _
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨by omega, by omega, by omega, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨by omega, by omega⟩, by omega, h4⟩

/-- A block that is given by a table: its starts, its options, each of which lists the words at
these starts, and a set of vertices that it connects. -/
structure Blk where
  /-- the starts -/
  st : List (ℕ × Bool)
  /-- the options -/
  opts : List (List (List ℕ))
  /-- a set of vertices that is connected by the block -/
  conn : List ℕ

/-- The set of families that is described by a list of blocks. -/
def prodSet (bs : List Blk) : Set (Start ℕ → List ℕ) := {σ | ∀ b ∈ bs, b.st.map σ ∈ b.opts}

/-- The word `w` begins at the origin of `s`, has distinct letters and satisfies the sign
condition. -/
def wordOK (s : ℕ × Bool) (w : List ℕ) : Bool :=
  (w.head? == some s.1) && decide w.Nodup &&
    w.tail.all fun u => bif s.2 then s.1.blt u else u.blt s.1

/-- The last letters of the words of an option. -/
def lasts (o : List (List ℕ)) : List (Option ℕ) := o.map List.getLast?

/-- The pairs of consecutive letters of the words of an option. -/
def pairsOf (o : List (List ℕ)) : List (ℕ × ℕ) := o.flatMap cods

/-- The pair of vertices for which the second list of last letters arises from the first one by an
exchange. -/
def exch (l l' : List (Option ℕ)) : List (ℕ × ℕ) :=
  match (l.zip l').filter fun p => p.1 != p.2 with
  | [(some u, some w), (some w', some u')] => bif u == u' && w == w' then [(u, w)] else []
  | _ => []

/-- One round of the computation of a component. -/
def grow (E : List (ℕ × ℕ)) (S : List ℕ) : List ℕ :=
  E.foldl (fun S p => bif S.contains p.1 then (bif S.contains p.2 then S else p.2 :: S)
    else (bif S.contains p.2 then p.1 :: S else S)) S

/-- The component after `n` rounds. -/
def reach (E : List (ℕ × ℕ)) : ℕ → List ℕ → List ℕ
  | 0, S => S
  | n + 1, S => reach E n (grow E S)

/-- All vertices of `U` are connected by the exchanges that are available at the option `o`. -/
def connOK (opts : List (List (List ℕ))) (U : List ℕ) (o : List (List ℕ)) : Bool :=
  match U with
  | [] => true
  | c :: _ =>
    let R := reach (opts.flatMap fun o' => exch (lasts o) (lasts o')) 6 [c]
    U.all R.contains

/-- The finite verifications for a single block. -/
def Blk.ok (b : Blk) : Bool :=
  match b.opts with
  | [] => false
  | o₀ :: _ => decide b.st.Nodup && b.opts.all fun o =>
    (o.length == b.st.length) && ((b.st.zip o).all fun p => wordOK p.1 p.2) &&
      (pairsOf o).isPerm (pairsOf o₀) && (lasts o).isPerm (lasts o₀) && connOK b.opts b.conn o

theorem exists_map_eq {α β : Type*} [DecidableEq α] [Inhabited β] : ∀ {l : List α} {o : List β},
    l.Nodup → o.length = l.length → ∃ f : α → β, l.map f = o
  | [], o, _, h => ⟨fun _ => default, by rw [List.length_eq_zero_iff.1 h]; rfl⟩
  | a :: l, [], _, h => by simp at h
  | a :: l, x :: o, hn, h => by
    obtain ⟨hal, hn⟩ := List.nodup_cons.1 hn
    obtain ⟨f, hf⟩ := exists_map_eq hn (by simpa using h)
    refine ⟨Function.update f a x, ?_⟩
    rw [List.map_cons, Function.update_self, ← hf]
    congr 1
    refine List.map_congr_left fun c hc => Function.update_of_ne ?_ _ _
    rintro rfl
    exact hal hc

theorem mem_zip_map {α β : Type*} (f : α → β) {l : List α} {s : α} (hs : s ∈ l) :
    (s, f s) ∈ l.zip (l.map f) := by
  induction l with
  | nil => cases hs
  | cons a l ih =>
    rw [List.map_cons, List.zip_cons_cons]
    rcases List.mem_cons.1 hs with rfl | hs
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih hs)

variable {b : Blk} {bs : List Blk} {D : OGraph ℕ}

theorem sum_toFinset {st : List (ℕ × Bool)} (hn : st.Nodup) (f : Start ℕ → ℕ) :
    ∑ s ∈ st.toFinset, f s = (st.map f).sum := List.sum_toFinset f hn

theorem sum_ec_map (st : List (ℕ × Bool)) (β : Start ℕ → List ℕ) (u v : ℕ) :
    (st.map fun s => ec (β s) u v).sum =
      (pairsOf (st.map β)).count (min u v, max u v) := by
  induction st with
  | nil => rfl
  | cons s st ih =>
    rw [List.map_cons, List.sum_cons, ih, List.map_cons, pairsOf, pairsOf, List.flatMap_cons,
      List.count_append, ec_eq_count]

theorem sum_lc_map (st : List (ℕ × Bool)) (β : Start ℕ → List ℕ) (v : ℕ) :
    (st.map fun s => lc (β s) v).sum = (lasts (st.map β)).count (some v) := by
  induction st with
  | nil => rfl
  | cons s st ih =>
    rw [List.map_cons, List.sum_cons, ih, List.map_cons, lasts, lasts, List.map_cons,
      List.count_cons, add_comm]
    congr 1
    unfold lc
    simp

theorem wordOK_iff {s : ℕ × Bool} {w : List ℕ} (h : wordOK s w = true)
    (hr : ∀ u, D.rank u = (u : ℤ)) :
    w.head? = some s.1 ∧ w.Nodup ∧ ∀ u ∈ w.tail, SignOK D s u := by
  simp only [wordOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at h
  refine ⟨h.1.1, h.1.2, fun u hu => ?_⟩
  have h3 := h.2 u hu
  obtain ⟨t, _ | _⟩ := s
  · rw [signOK_false, hr, hr]
    simpa using h3
  · rw [signOK_true, hr, hr]
    simpa using h3

/-- The facts that are verified by `Blk.ok`. -/
theorem Blk.ok_spec (h : b.ok = true) : ∃ o₀ ∈ b.opts, b.st.Nodup ∧ ∀ o ∈ b.opts,
    o.length = b.st.length ∧ (∀ p ∈ b.st.zip o, wordOK p.1 p.2 = true) ∧
      (pairsOf o).Perm (pairsOf o₀) ∧ (lasts o).Perm (lasts o₀) ∧
        connOK b.opts b.conn o = true := by
  unfold Blk.ok at h
  split at h
  · cases h
  · next o₀ l he =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq,
      List.isPerm_iff] at h
    refine ⟨o₀, by rw [he]; simp, h.1, fun o ho => ?_⟩
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h.2 o ho
    exact ⟨h1, h2, h3, h4, h5⟩

/-- The set of partial families of a table. -/
def Blk.fam (b : Blk) : Set (Start ℕ → List ℕ) := {β | b.st.map β ∈ b.opts}

/-- The first option. -/
def Blk.hd (b : Blk) : List (List ℕ) := b.opts.headD []

theorem Blk.isBlock (h : b.ok = true) (hr : ∀ u, D.rank u = (u : ℤ)) :
    IsBlock D b.st.toFinset b.fam (fun u v => (pairsOf b.hd).count (min u v, max u v))
      fun v => (lasts b.hd).count (some v) := by
  have hhd : ∃ l, b.opts = b.hd :: l := by
    unfold Blk.ok at h
    unfold Blk.hd
    split at h
    · cases h
    · next o₀ l he => exact ⟨l, by rw [he]; rfl⟩
  obtain ⟨o₀, ho₀, hn, H⟩ := Blk.ok_spec h
  have hd : b.hd ∈ b.opts := by obtain ⟨l, hl⟩ := hhd; rw [hl]; simp
  have hword : ∀ β ∈ b.fam, ∀ s ∈ b.st.toFinset, wordOK s (β s) = true := by
    intro β hβ s hs
    exact (H _ hβ).2.1 (s, β s) (mem_zip_map β (List.mem_toFinset.1 hs))
  refine ⟨?_, fun β hβ s hs => (wordOK_iff (D := D) (hword β hβ s hs) hr).1,
    fun β hβ s hs => (wordOK_iff (D := D) (hword β hβ s hs) hr).2.1,
    fun β hβ s hs => (wordOK_iff (hword β hβ s hs) hr).2.2, fun β hβ u v => ?_, fun β hβ v => ?_⟩
  · obtain ⟨β, hβ⟩ := exists_map_eq hn (H _ ho₀).1
    exact ⟨β, by rw [Blk.fam, Set.mem_ofPred_eq, hβ]; exact ho₀⟩
  · rw [sum_toFinset hn, sum_ec_map]
    exact ((H _ hβ).2.2.1.trans (H _ hd).2.2.1.symm).count_eq _
  · rw [sum_toFinset hn, sum_lc_map]
    exact ((H _ hβ).2.2.2.1.trans (H _ hd).2.2.2.1.symm).count_eq _

theorem exch_spec {T : List (ℕ × Bool)} {β β' : Start ℕ → List ℕ} {u w : ℕ}
    (h : (u, w) ∈ exch (lasts (T.map β)) (lasts (T.map β'))) : ExchOn T.toFinset β β' u w := by
  have hz : (lasts (T.map β)).zip (lasts (T.map β')) =
      T.map fun s => ((β s).getLast?, (β' s).getLast?) := by
    rw [lasts, lasts, List.map_map, List.map_map, List.zip_map']
    rfl
  unfold exch at h
  rw [hz, List.filter_map] at h
  split at h
  · next u₁ w₁ w₂ u₂ he =>
    cases hc : (u₁ == u₂ && w₁ == w₂) with
    | false => rw [hc] at h; simp at h
    | true =>
      rw [hc] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      obtain ⟨rfl, rfl⟩ : u = u₁ ∧ w = w₁ := by simpa using h
      obtain ⟨a, l, hl, ha, h'⟩ := List.map_eq_cons_iff.1 he
      obtain ⟨c, l', rfl, hc, h''⟩ := List.map_eq_cons_iff.1 h'
      obtain rfl : l' = [] := by simpa using h''
      have hmem : ∀ s, s ∈ T ∧ (β s).getLast? ≠ (β' s).getLast? ↔ s = a ∨ s = c := by
        intro s
        have : s ∈ List.filter ((fun p : Option ℕ × Option ℕ => p.1 != p.2) ∘
          fun s => ((β s).getLast?, (β' s).getLast?)) T ↔ s ∈ [a, c] := by rw [hl]
        rw [List.mem_filter] at this
        simpa using this
      have ha' := (hmem a).2 (Or.inl rfl)
      have hc' := (hmem c).2 (Or.inr rfl)
      obtain ⟨a1, a2⟩ := Prod.mk.inj ha
      obtain ⟨c1, c2⟩ := Prod.mk.inj hc
      refine ⟨fun e => ha'.2 (by rw [a1, a2, e]), a, List.mem_toFinset.2 ha'.1, c,
        List.mem_toFinset.2 hc'.1, a1, c1, a2, c2, fun s hs h1 h2 => ?_⟩
      by_contra hne
      rcases (hmem s).1 ⟨List.mem_toFinset.1 hs, fun e => hne e.symm⟩ with h | h
      · exact h1 h
      · exact h2 h
  · cases h

theorem ExchOn.symm {T : Finset (Start ℕ)} {β β' : Start ℕ → List ℕ} {u w : ℕ}
    (h : ExchOn T β β' u w) : ExchOn T β β' w u := by
  obtain ⟨h0, a, ha, b, hb, h1, h2, h3, h4, h5⟩ := h
  exact ⟨h0.symm, b, hb, a, ha, h2, h1, h4, h3, fun c hc h h' => h5 c hc h' h⟩

section Reach

variable {r : ℕ → ℕ → Prop} {E : List (ℕ × ℕ)} {c : ℕ}

theorem grow_spec (hE : ∀ p ∈ E, r p.1 p.2 ∧ r p.2 p.1) : ∀ (S : List ℕ),
    (∀ x ∈ S, Relation.ReflTransGen r c x) → ∀ x ∈ grow E S, Relation.ReflTransGen r c x := by
  induction E with
  | nil => exact fun S hS => hS
  | cons p E ih =>
    intro S hS
    refine ih (fun q hq => hE q (List.mem_cons_of_mem _ hq)) _ ?_
    obtain ⟨h1, h2⟩ := hE p (by simp)
    cases k1 : S.contains p.1 <;> cases k2 : S.contains p.2 <;>
      simp only [k1, k2, Bool.cond_true, Bool.cond_false]
    · exact hS
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact (hS _ (List.contains_iff_mem.1 k2)).tail h2
      · exact hS x hx
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact (hS _ (List.contains_iff_mem.1 k1)).tail h1
      · exact hS x hx
    · exact hS

theorem reach_spec (hE : ∀ p ∈ E, r p.1 p.2 ∧ r p.2 p.1) : ∀ (n : ℕ) (S : List ℕ),
    (∀ x ∈ S, Relation.ReflTransGen r c x) → ∀ x ∈ reach E n S, Relation.ReflTransGen r c x
  | 0, _, hS => hS
  | n + 1, S, hS => reach_spec hE n _ (grow_spec hE S hS)

theorem reflTransGen_symm (hr : ∀ a b, r a b → r b a) {a b : ℕ}
    (h : Relation.ReflTransGen r a b) : Relation.ReflTransGen r b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ h ih => exact (Relation.ReflTransGen.single (hr _ _ h)).trans ih

end Reach

theorem connOK_spec {T : List (ℕ × Bool)} {opts : List (List (List ℕ))} {U : List ℕ}
    (hn : T.Nodup) (hlen : ∀ o ∈ opts, o.length = T.length) {β : Start ℕ → List ℕ}
    (h : connOK opts U (T.map β) = true) : ∀ u ∈ U, ∀ w ∈ U,
    Relation.ReflTransGen (fun a b => ∃ β' : Start ℕ → List ℕ, T.map β' ∈ opts ∧
      ExchOn T.toFinset β β' a b) u w := by
  have hsymm : ∀ a b, (∃ β' : Start ℕ → List ℕ, T.map β' ∈ opts ∧ ExchOn T.toFinset β β' a b) →
      ∃ β' : Start ℕ → List ℕ, T.map β' ∈ opts ∧ ExchOn T.toFinset β β' b a := by
    rintro a b ⟨β', h1, h2⟩; exact ⟨β', h1, h2.symm⟩
  cases U with
  | nil => intro u hu; cases hu
  | cons c U =>
    have key : ∀ u ∈ c :: U, Relation.ReflTransGen (fun a b => ∃ β' : Start ℕ → List ℕ,
        T.map β' ∈ opts ∧ ExchOn T.toFinset β β' a b) c u := by
      intro u hu
      have := (List.all_eq_true.1 h) u hu
      refine reach_spec ?_ 6 [c] ?_ u (List.contains_iff_mem.1 this)
      · rintro ⟨x, y⟩ hp
        obtain ⟨o', ho', hp⟩ := List.mem_flatMap.1 hp
        obtain ⟨β', rfl⟩ := exists_map_eq hn (hlen o' ho')
        have := exch_spec hp
        exact ⟨⟨β', ho', this⟩, ⟨β', ho', this.symm⟩⟩
      · intro x hx
        obtain rfl : x = c := by simpa using hx
        exact Relation.ReflTransGen.refl
    exact fun u hu w hw => (reflTransGen_symm hsymm (key u hu)).trans (key w hw)

theorem Blk.connects (h : b.ok = true) : Connects b.st.toFinset b.fam {u | u ∈ b.conn} := by
  obtain ⟨o₀, _, hn, H⟩ := Blk.ok_spec h
  intro β hβ u hu w hw
  exact connOK_spec hn (fun o ho => (H o ho).1) (H _ hβ).2.2.2.2 u hu w hw

/-- One round of the computation of the component of a vertex under the sets of the blocks. -/
def linkRound (bs : List Blk) (S : List ℕ) : List ℕ :=
  bs.foldl (fun S b => bif b.conn.any S.contains then b.conn ++ S else S) S

/-- The finite verifications for a product of blocks on `mkGraph lo k a`. -/
def check (lo k : ℕ) (a : ℕ → ℕ → Bool) (bs : List Blk) : Bool :=
  bs.all Blk.ok &&
    (bs.flatMap Blk.st).isPerm (List.range' lo k ×ˢ [true, false]) &&
    (bs.flatMap fun b => pairsOf b.hd).isPerm (edgeList lo k a ++ edgeList lo k a) &&
    (bs.flatMap fun b => lasts b.hd).isPerm
      ((List.range' lo k).map some ++ (List.range' lo k).map some) &&
    (List.range' lo k).all (linkRound bs (linkRound bs (linkRound bs [lo]))).contains

theorem linkRound_spec {r : ℕ → ℕ → Prop} {c : ℕ}
    (hr : ∀ b ∈ bs, ∀ x ∈ b.conn, ∀ y ∈ b.conn, r x y) : ∀ (S : List ℕ),
    (∀ x ∈ S, Relation.ReflTransGen r c x) → ∀ x ∈ linkRound bs S, Relation.ReflTransGen r c x := by
  induction bs with
  | nil => exact fun S hS => hS
  | cons b bs ih =>
    intro S hS
    refine ih (fun q hq => hr q (List.mem_cons_of_mem _ hq)) _ ?_
    cases k : b.conn.any S.contains <;> simp only [k, Bool.cond_true, Bool.cond_false]
    · exact hS
    · obtain ⟨y, hy, hy'⟩ := List.any_eq_true.1 k
      intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact (hS y (List.contains_iff_mem.1 hy')).tail (hr b (by simp) y hy x hx)
      · exact hS x hx

theorem sum_fin_flatMap {α : Type*} [BEq α] (f : Blk → List α) (x : α) (bs : List Blk) :
    ∑ i : Fin bs.length, (f bs[i]).count x = (bs.flatMap f).count x := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.flatMap_cons, List.count_append, ← ih]
    exact Fin.sum_univ_succ (n := bs.length) fun i => (f (b :: bs)[i]).count x

/-- **Soundness of the checker**: the product of blocks given by tables that pass the check is a
flexible set of systems (Lemmas `A2:blocks` and `cor:exchange`). -/
theorem flexibleSet_of_check {lo k : ℕ} {a : ℕ → ℕ → Bool} (h : check lo k a bs = true) :
    FlexibleSet (mkGraph lo k a) (prodSet bs) := by
  classical
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.isPerm_iff] at h
  obtain ⟨⟨⟨⟨hok, hst⟩, hinv⟩, hlast⟩, hlink⟩ := h
  have hr : ∀ u, (mkGraph lo k a).rank u = (u : ℤ) := fun _ => rfl
  have hnod : (bs.flatMap Blk.st).Nodup :=
    hst.nodup_iff.2 (List.Nodup.product List.nodup_range' (by decide))
  have hget : ∀ i : Fin bs.length, bs[i] ∈ bs := fun i => List.getElem_mem _
  have hset : prodSet bs = prodBlocks (fun i : Fin bs.length => (bs[i]).st.toFinset)
      fun i => (bs[i]).fam := by
    ext σ
    constructor
    · exact fun h i => ⟨σ, h _ (hget i), fun s _ => rfl⟩
    · intro h b hb
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hb
      obtain ⟨β, hβ, h⟩ := h ⟨i, hi⟩
      have e : (bs[i]).st.map σ = (bs[i]).st.map β :=
        List.map_congr_left fun s hs => h s (List.mem_toFinset.2 hs)
      rw [e]
      exact hβ
  rw [hset]
  refine flexibleSet_of_blocks (fun i => Blk.isBlock (hok _ (hget i)) hr) ?_ (fun s => ?_)
    (fun u v h => ?_) (fun u v h => ?_) (fun v hv => ?_)
    (fun i : Fin bs.length => {u | u ∈ (bs[i]).conn})
    (fun i => ⟨i, Blk.connects (hok _ (hget i))⟩) ?_
  · have hp := (List.nodup_flatMap.1 hnod).2
    rw [List.pairwise_iff_getElem] at hp
    intro i j hij
    rw [List.disjoint_toFinset_iff_disjoint]
    rcases lt_or_gt_of_ne hij with h | h
    · exact hp i j i.2 j.2 h
    · exact (hp j i j.2 i.2 h).symm
  · rw [OGraph.mem_starts, mem_mkGraph]
    have := hst.mem_iff (a := s)
    rw [List.mem_flatMap] at this
    have h2 : s ∈ List.range' lo k ×ˢ [true, false] ↔ lo ≤ s.1 ∧ s.1 < lo + k := by
      obtain ⟨t, ε⟩ := s
      rw [List.mem_product, List.mem_range'_1]
      cases ε <;> simp
    rw [← h2, ← this]
    constructor
    · rintro ⟨b, hb, h⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hb
      exact ⟨⟨i, hi⟩, List.mem_toFinset.2 h⟩
    · rintro ⟨i, h⟩
      exact ⟨_, hget i, List.mem_toFinset.1 h⟩
  · rw [sum_fin_flatMap (fun b => pairsOf b.hd), hinv.count_eq, List.count_append, count_edgeList,
      ite_eq_left h]
  · rw [sum_fin_flatMap (fun b => pairsOf b.hd), hinv.count_eq, List.count_append, count_edgeList,
      ite_eq_right h]
  · rw [sum_fin_flatMap (fun b => lasts b.hd), hlast.count_eq, List.count_append,
      List.count_map_of_injective _ _ (Option.some_injective _),
      List.count_eq_one_of_mem List.nodup_range' (List.mem_range'_1.2 (mem_mkGraph.1 hv))]
  · have hrel : ∀ b ∈ bs, ∀ x ∈ b.conn, ∀ y ∈ b.conn,
        ∃ i : Fin bs.length, x ∈ {u | u ∈ (bs[i]).conn} ∧ y ∈ {u | u ∈ (bs[i]).conn} := by
      intro b hb x hx y hy
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hb
      exact ⟨⟨i, hi⟩, hx, hy⟩
    have key : ∀ u ∈ (mkGraph lo k a).verts, Relation.ReflTransGen
        (fun x y => ∃ i : Fin bs.length, x ∈ {u | u ∈ (bs[i]).conn} ∧
          y ∈ {u | u ∈ (bs[i]).conn}) lo u := by
      intro u hu
      have := hlink u (List.mem_range'_1.2 (mem_mkGraph.1 hu))
      refine linkRound_spec hrel _ (linkRound_spec hrel _ (linkRound_spec hrel [lo] ?_)) u
        (List.contains_iff_mem.1 this)
      intro x hx
      obtain rfl : x = lo := by simpa using hx
      exact Relation.ReflTransGen.refl
    exact fun u hu w hw => (reflTransGen_symm (fun a b ⟨i, h, h'⟩ => ⟨i, h', h⟩)
      (key u hu)).trans (key w hw)

/-! ### Properties of the words -/

/-- In every option of the block that contains `s` the word at `s` satisfies `q`. -/
def holdsAt (bs : List Blk) (s : ℕ × Bool) (q : List ℕ → Bool) : Bool :=
  bs.any fun b => b.st.contains s && b.opts.all fun o => (b.st.zip o).all fun p =>
    (p.1 != s) || q p.2

theorem holdsAt_spec {s : ℕ × Bool} {q : List ℕ → Bool} (h : holdsAt bs s q = true)
    {σ : Start ℕ → List ℕ} (hσ : σ ∈ prodSet bs) : q (σ s) = true := by
  obtain ⟨b, hb, h⟩ := List.any_eq_true.1 h
  rw [Bool.and_eq_true] at h
  have h2 := List.all_eq_true.1 (List.all_eq_true.1 h.2 _ (hσ b hb)) (s, σ s)
    (mem_zip_map σ (List.contains_iff_mem.1 h.1))
  simpa using h2

/-! ### Reflection and shift -/

/-- The reflection of a block. -/
def Blk.refl (m : ℕ) (b : Blk) : Blk :=
  ⟨b.st.map fun s => (m - s.1, !s.2), b.opts.map fun o => o.map fun w => w.map fun u => m - u,
    b.conn.map fun u => m - u⟩

/-! ### Tables of strong double systems -/

/-- The finite verifications for a table of rows of a strong double system on `mkGraph lo k a`; the
words at `lo⁺` and `lo⁻` are the paths at `F₁` and `F₂`. -/
def checkRows (lo k : ℕ) (a : ℕ → ℕ → Bool) (st : List (ℕ × Bool))
    (rows : List (List (List ℕ))) : Bool :=
  (match rows with | [] => false | _ => true) && Nat.blt 0 k &&
    st.isPerm (List.range' lo k ×ˢ [true, false]) && rows.all fun o =>
      (o.length == st.length) &&
      ((st.zip o).all fun p => wordOK (bif p.1 == (lo, false) then (lo, true) else p.1) p.2) &&
      ((st.zip o).all fun p => (p.1.1 != lo) || Nat.ble 2 p.2.length) &&
      (pairsOf o).isPerm (edgeList lo k a ++ edgeList lo k a) &&
      (lasts o).isPerm ((List.range' lo k).map some ++ (List.range' lo k).map some) &&
      connOK rows (List.range' lo k) o

/-- **Soundness of the checker for rows** (Lemma `lem:exchange`): a table that passes the check is a
strong double system. -/
theorem strongDouble_of_rows {lo k : ℕ} {a : ℕ → ℕ → Bool} {st : List (ℕ × Bool)}
    {rows : List (List (List ℕ))} (h : checkRows lo k a st rows = true) :
    StrongDouble (mkGraph lo k a) lo {σ | st.map σ ∈ rows} := by
  classical
  simp only [checkRows, Bool.and_eq_true, List.all_eq_true, List.isPerm_iff, beq_iff_eq,
    Nat.blt_eq] at h
  obtain ⟨⟨⟨hne, hk⟩, hst⟩, hrows⟩ := h
  have hr : ∀ u, (mkGraph lo k a).rank u = (u : ℤ) := fun _ => rfl
  have hnod : st.Nodup := hst.nodup_iff.2 (List.Nodup.product List.nodup_range' (by decide))
  have hmem : ∀ s, s ∈ (mkGraph lo k a).starts ↔ s ∈ st := fun s => by
    rw [OGraph.mem_starts, mem_mkGraph, hst.mem_iff]
    obtain ⟨t, ε⟩ := s
    rw [List.mem_product, List.mem_range'_1]
    cases ε <;> simp
  have hstarts : (mkGraph lo k a).starts = st.toFinset := by
    ext s; rw [hmem, List.mem_toFinset]
  have hzip : ∀ (σ : Start ℕ → List ℕ), ∀ s ∈ st, (s, σ s) ∈ st.zip (st.map σ) :=
    fun σ s hs => mem_zip_map σ hs
  have hlo : lo ∈ (mkGraph lo k a).verts := mem_mkGraph.2 ⟨le_rfl, by omega⟩
  have hrel : ∀ σ : Start ℕ → List ℕ, st.map σ ∈ rows →
      IsRelaxedSystem (mkGraph lo k a) {(lo, false)} σ := by
    intro σ hσ
    obtain ⟨⟨⟨⟨⟨-, h1⟩, -⟩, h3⟩, h4⟩, -⟩ := hrows _ hσ
    have hsum : ∀ u v, ∑ s ∈ (mkGraph lo k a).starts, ec (σ s) u v =
        if (mkGraph lo k a).graph.Adj u v then 2 else 0 := by
      intro u v
      rw [hstarts, sum_toFinset hnod, sum_ec_map, h3.count_eq, List.count_append, count_edgeList]
      split_ifs <;> rfl
    have hchain : ∀ s ∈ (mkGraph lo k a).starts,
        (σ s).IsChain (mkGraph lo k a).graph.Adj := by
      intro s hs
      refine isChain_of_ec fun u v h => ?_
      by_contra hn
      have h5 := hsum u v
      rw [ite_eq_right hn] at h5
      have := (Finset.sum_eq_zero_iff.1 h5) s hs
      omega
    refine isRelaxedSystem_of_sums (fun s hs hf => ?_) (fun s hs hf => ?_)
      (fun u v h => by rw [hsum, ite_eq_left h]) fun v hv => ?_
    · have h5 := h1 _ (hzip σ s ((hmem s).1 hs))
      have h6 : (s == (lo, false)) = false := beq_false_of_ne hf
      rw [h6] at h5
      obtain ⟨h7, h8, h9⟩ := wordOK_iff (D := mkGraph lo k a) h5 hr
      exact ⟨h7, hchain s hs, h8, h9⟩
    · obtain rfl : s = (lo, false) := hf
      have h5 := h1 _ (hzip σ _ ((hmem _).1 hs))
      have h6 : (((lo, false) : ℕ × Bool) == (lo, false)) = true := beq_self_eq_true _
      rw [h6] at h5
      obtain ⟨h7, h8, h9⟩ := wordOK_iff (D := mkGraph lo k a) h5 hr
      exact ⟨h7, hchain _ hs, h8⟩
    · rw [hstarts, sum_toFinset hnod, sum_lc_map, h4.count_eq, List.count_append,
        List.count_map_of_injective _ _ (Option.some_injective _),
        List.count_eq_one_of_mem List.nodup_range' (List.mem_range'_1.2 (mem_mkGraph.1 hv))]
  refine ⟨hlo, fun u hu => ?_, ⟨fun σ hσ => hrel σ hσ, fun M => ?_⟩, fun σ hσ => ?_⟩
  · rw [hr, hr]; exact_mod_cast (mem_mkGraph.1 hu).1
  · have hlen : ∀ o ∈ rows, o.length = st.length := fun o ho => (hrows o ho).1.1.1.1.1
    have hp : ∀ t ∈ (fun σ (s : (mkGraph lo k a).Port) => (σ s.1).getLast?) ''
        {σ : Start ℕ → List ℕ | st.map σ ∈ rows}, Paired t := by
      rintro _ ⟨σ, hσ, rfl⟩
      exact Pair.relaxed_paired (hrel σ hσ)
    have hne' : {σ : Start ℕ → List ℕ | st.map σ ∈ rows}.Nonempty := by
      obtain ⟨o, ho⟩ : ∃ o, o ∈ rows := by
        cases rows with
        | nil => cases hne
        | cons o _ => exact ⟨o, by simp⟩
      obtain ⟨σ, hσ⟩ := exists_map_eq hnod (hlen o ho)
      exact ⟨σ, by rw [Set.mem_ofPred_eq, hσ]; exact ho⟩
    suffices hx : _ by
      obtain ⟨_, ⟨σ, hσ, rfl⟩, h⟩ := exists_famCloses_of_exchange (hne'.image _) hp hx M
      exact ⟨σ, hσ, h⟩
    rintro _ ⟨σ, hσ, rfl⟩ x y
    have hlast : ∀ x : (mkGraph lo k a).Port,
        ∃ u ∈ List.range' lo k, (σ x.1).getLast? = some u := by
      intro x
      have h4 := (hrows _ hσ).1.2
      have : (σ x.1).getLast? ∈ lasts (st.map σ) := by
        rw [lasts, List.map_map, List.mem_map]
        exact ⟨x.1, (hmem _).1 (OGraph.mem_starts.2 x.2), rfl⟩
      rw [h4.mem_iff, List.mem_append, or_self, List.mem_map] at this
      obtain ⟨u, hu, e⟩ := this
      exact ⟨u, hu, e.symm⟩
    obtain ⟨u, hu, hu'⟩ := hlast x
    obtain ⟨w, hw, hw'⟩ := hlast y
    dsimp only
    rw [hu', hw']
    refine Relation.ReflTransGen.lift some ?_ _ _
      (connOK_spec hnod hlen (hrows _ hσ).2 u hu w hw)
    rintro a b ⟨σ', hσ', hab, p, hp, q, hq, h1, h2, h3, h4, h5⟩
    rw [← hstarts] at hp hq h5
    refine ⟨_, ⟨σ', hσ', rfl⟩, fun e => hab (Option.some.inj e), ⟨p, OGraph.mem_starts.1 hp⟩,
      ⟨q, OGraph.mem_starts.1 hq⟩, h1, h2, h3, h4, fun c hc hc' => ?_⟩
    exact h5 c.1 (OGraph.mem_starts.2 c.2) (fun e => hc (Subtype.ext e))
      fun e => hc' (Subtype.ext e)
  · have h2 := (hrows _ hσ).1.1.1.2
    have : ∀ ε, 2 ≤ (σ (lo, ε)).length := by
      intro ε
      have h5 := h2 _ (hzip σ (lo, ε) ((hmem _).1 (OGraph.mem_starts.2 hlo)))
      simpa using h5
    exact ⟨this true, this false⟩

end Eppdc.Double
