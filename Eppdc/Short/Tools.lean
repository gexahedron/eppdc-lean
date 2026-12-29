module

public import Eppdc.Short.Data
public import Eppdc.Short.Std

/-!
# Sets of systems that depend on the exterior matching

Tools for Lemmas `A2:sixlow` and `A2:sixtwo`.

* `forall_mem_product`: a property of all words of all options holds in every member of the product.
* `tlab_const`: a start whose word ends at the same vertex in all options.
* `Fits.swap`: replace the option of one block.
* `Fits.exists_closes`: Lemma `A2:reduce` for a product of blocks.
* `reach_one`, `reach_two`: a pair of the terminal matching, or two pairs, that form no cycle with
  the pairs of `M` are linked to the other terminal vertices.  This takes the place of the
  contraction of these pairs (`lem:contract`).
* `improve_three`: the exchange that is carried out after a link has been suppressed (`lem:link`).
-/

@[expose] public section

namespace Eppdc.Short

open Relation

/-- All words of all options have the property `p`. -/
def allB (Bs : List Block) (p : Entry → Bool) : Bool :=
  Bs.all fun B => B.opts.all fun o => o.all p

theorem forall_mem_product {Bs : List Block} {p : Entry → Bool} (h : allB Bs p = true)
    {L : List Entry} (hL : L ∈ product Bs) : ∀ x ∈ L, p x = true := by
  obtain ⟨os, hos, rfl⟩ := hL
  simp only [allB, List.all_eq_true] at h
  induction hos with
  | nil => simp
  | @cons B o Bs os hd _ ih =>
    intro x hx
    rw [List.flatten_cons, List.mem_append] at hx
    rcases hx with hx | hx
    · exact h B List.mem_cons_self o hd x hx
    · exact ih (fun B hB => h B (List.mem_cons_of_mem _ hB)) x hx

/-- In all options the word at the start `s` ends at `v`. -/
def constB (Bs : List Block) (s : ℕ × Bool) (v : ℕ) : Bool :=
  allB Bs fun x => !(x.1 == s) || last x.2 == v

/-- The option `o` has a word at the start `s` that ends at `v`. -/
def valB (o : List Entry) (s : ℕ × Bool) (v : ℕ) : Bool :=
  o.any fun x => x.1 == s && last x.2 == v

variable {m : ℕ} {adj : ℕ → ℕ → Bool} {Bs : List Block} {L : List Entry}

theorem tlab_const (h : Fits m adj Bs) (hL : L ∈ product Bs) (s : Start (Fin (m + 1))) (v : ℕ)
    (hc : constB Bs (s.1, s.2) v = true) : tlab m L s = v := by
  have := forall_mem_product hc hL _ ((h.isFam hL).mem_look' s)
  simpa [tlab] using this

theorem tlab_val (H : IsFam m adj L) {o : List Entry} (ho : ∀ x ∈ o, x ∈ L)
    (s : Start (Fin (m + 1))) (v : ℕ) (hc : valB o (s.1, s.2) v = true) : tlab m L s = v := by
  simp only [valB, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨x, hx, h1, h2⟩ := hc
  rw [H.tlab_of_mem (ho x hx) h1, h2]

/-- The option of one block can be replaced; the other words do not change. -/
theorem Fits.swap (h : Fits m adj Bs) {B : Block} (hB : B ∈ Bs) (hL : L ∈ product Bs) :
    ∃ o ∈ B.opts, (∀ x ∈ o, x ∈ L) ∧ ∀ o' ∈ B.opts, ∃ L' ∈ product Bs, (∀ x ∈ o', x ∈ L') ∧
      ∀ s : Start (Fin (m + 1)), ((s.1 : ℕ), s.2) ∉ o.map Prod.fst → tlab m L' s = tlab m L s := by
  have H := h.isFam hL
  obtain ⟨os, hos, rfl⟩ := hL
  obtain ⟨o, ho, os₁, os₂, rfl, hrep⟩ := hos.replace hB
  refine ⟨o, ho, fun z hz => ?_, fun o' ho' => ⟨_, ⟨_, hrep o' ho', rfl⟩, fun z hz => ?_, ?_⟩⟩
  · simp only [List.flatten_append, List.flatten_cons, List.mem_append]; tauto
  · simp only [List.flatten_append, List.flatten_cons, List.mem_append]; tauto
  · intro s hs
    have H' := h.isFam ⟨_, hrep o' ho', rfl⟩
    have hz := H.mem_look' s
    refine H'.tlab_of_mem (x := (((s.1 : ℕ), s.2), _)) ?_ rfl
    simp only [List.flatten_append, List.flatten_cons, List.mem_append] at hz ⊢
    rcases hz with hz | hz | hz
    · exact Or.inl hz
    · exact absurd (List.mem_map_of_mem (f := Prod.fst) hz) hs
    · exact Or.inr (Or.inr hz)

/-- **Lemma `A2:reduce`** for a product of blocks: if at every member all terminal vertices are
linked to `v₀`, then some member closes `M`. -/
theorem Fits.exists_closes (h : Fits m adj Bs) (M : PerfMatching (Start (Fin (m + 1)))) (v₀ : ℕ)
    (hl : ∀ L ∈ product Bs, ∀ v ≤ m, ReflTransGen (Linked (product Bs) (tlab m) M L) v₀ v) :
    ∃ L, IsFam m adj L ∧ ∀ x y, Conn M (tlab m L) x y := by
  obtain ⟨L, hL, hc⟩ := exists_conn_of_linked (t := tlab m) (M := M) h.nonempty
    fun L hL x y => (rtg_symm (fun _ _ => Linked.symm) (hl L hL _ ((h.isFam hL).tlab_le x))).trans
      (hl L hL _ ((h.isFam hL).tlab_le y))
  exact ⟨L, h.isFam hL, hc⟩

section Abstract

variable {S : Type*} {t : S → ℕ} {M : PerfMatching S} {P : ℕ → Prop}

theorem two_ports (ht : Paired t) {a b y : S} (hab : a ≠ b) (h : t b = t a) (hy : t y = t a) :
    y = a ∨ y = b := by
  by_cases h1 : y = a
  · exact Or.inl h1
  · exact Or.inr ((ht a).unique ⟨h1, hy⟩ ⟨hab.symm, h⟩)

/-- One pair `{a, b}` that is not a pair of `M`. -/
theorem reach_one (ht : Paired t) (hP : ∀ x, P (t (M.mate x)) → P (t x)) {a b : S} {v : ℕ}
    (hab : a ≠ b) (ha : t a = v) (hb : t b = v) (hM : M.mate a ≠ b)
    (hrest : ∀ x, t x ≠ v → P (t x)) : P v := by
  rw [← ha]
  refine hP a (hrest _ fun h => ?_)
  rcases two_ports ht hab (hb.trans ha.symm) (h.trans ha.symm) with h | h
  · exact M.mate_ne a h
  · exact hM h

/-- Two pairs `{a, b}` and `{c, d}` that form no cycle with pairs of `M`. -/
theorem reach_two (ht : Paired t) (hP : ∀ x, P (t (M.mate x)) → P (t x)) {a b c d : S} {v w : ℕ}
    (hab : a ≠ b) (hcd : c ≠ d) (ha : t a = v) (hb : t b = v) (hc : t c = w) (hd : t d = w)
    (h1 : M.mate a ≠ b) (h2 : M.mate c ≠ d) (h3 : ¬ (M.mate a = c ∧ M.mate b = d))
    (h4 : ¬ (M.mate a = d ∧ M.mate b = c)) (hrest : ∀ x, t x ≠ v → t x ≠ w → P (t x)) :
    P v ∧ P w := by
  have pv : ∀ x, t x = v → x = a ∨ x = b := fun x hx =>
    two_ports ht hab (hb.trans ha.symm) (hx.trans ha.symm)
  have pw : ∀ x, t x = w → x = c ∨ x = d := fun x hx =>
    two_ports ht hcd (hd.trans hc.symm) (hx.trans hc.symm)
  have hv : P v := by
    by_contra hn
    have ka : M.mate a = c ∨ M.mate a = d := by
      apply pw
      by_contra h
      by_cases h' : t (M.mate a) = v
      · rcases pv _ h' with h' | h'
        · exact M.mate_ne a h'
        · exact h1 h'
      · exact hn (ha ▸ hP a (hrest _ h' h))
    have kb : M.mate b = c ∨ M.mate b = d := by
      apply pw
      by_contra h
      by_cases h' : t (M.mate b) = v
      · rcases pv _ h' with h' | h'
        · exact h1 ((M.mate_eq_comm).1 h')
        · exact M.mate_ne b h'
      · exact hn (hb ▸ hP b (hrest _ h' h))
    rcases ka with ka | ka <;> rcases kb with kb | kb
    · exact hab (M.injective (ka.trans kb.symm))
    · exact h3 ⟨ka, kb⟩
    · exact h4 ⟨ka, kb⟩
    · exact hab (M.injective (ka.trans kb.symm))
  refine ⟨hv, reach_one ht hP hcd hc hd h2 fun x hx => ?_⟩
  by_cases h' : t x = v
  · rw [h']; exact hv
  · exact hrest x h' hx

theorem paired_comp (ht : Paired t) (e : S ≃ S) : Paired (fun x => t (e x)) := by
  intro s
  obtain ⟨y, ⟨h1, h2⟩, h3⟩ := ht (e s)
  refine ⟨e.symm y, ⟨fun h => h1 (by rw [← h]; simp), by simpa using h2⟩, ?_⟩
  rintro z ⟨h4, h5⟩
  have := h3 (e z) ⟨fun h => h4 (e.injective h), h5⟩
  rw [← this]; simp

/-- The exchange after the suppression of a link (`lem:link`).  The terminal vertices of `a`, `b`,
`d` are permuted cyclically, and the other ports `p`, `q` with the terminal vertices of `b` and `d`
are connected for `t'`.  If `a` and `b` are not connected for `t`, then they are for `t'`, and all
connections persist. -/
theorem improve_three [Finite S] {t' : S → ℕ} (ht : Paired t) {a b d p q : S}
    (had : a ≠ d) (hbd : b ≠ d) (hpa : p ≠ a) (hpb : p ≠ b) (hpd : p ≠ d) (hqa : q ≠ a)
    (hqb : q ≠ b) (hqd : q ≠ d) (h1 : t' a = t d) (h2 : t' b = t a) (h3 : t' d = t b)
    (h4 : ∀ z, z ≠ a → z ≠ b → z ≠ d → t' z = t z) (hp : t p = t b) (hq : t q = t d)
    (hpq : Conn M t' p q) (hn : ¬ Conn M t a b) :
    Conn M t' a b ∧ ∀ x y, Conn M t x y → Conn M t' x y := by
  classical
  let t'' : S → ℕ := fun x => t (Equiv.swap a b x)
  have ht'' : Paired t'' := paired_comp ht _
  have ea : t'' a = t b := by simp [t'']
  have eb : t'' b = t a := by simp [t'']
  have ez : ∀ z, z ≠ a → z ≠ b → t'' z = t z := fun z h h' => by
    simp [t'', Equiv.swap_apply_of_ne_of_ne h h']
  obtain ⟨k1, k2⟩ := conn_of_exchange ht ht'' ea ez hn
  have key : ∀ {x y}, Conn M t'' x y → Conn M t' x y := by
    intro x y hxy
    refine conn_mono_of_linked (c := a) (d := d) (p := p) (q := q) ht'' ?_ ?_ ?_ hpa hpd hqa hqd
      ?_ ?_ hpq hxy
    · rw [h1, ez d had.symm hbd.symm]
    · rw [h3, ea]
    · intro z hza hzd
      by_cases hzb : z = b
      · rw [hzb, h2, eb]
      · rw [h4 z hza hzb hzd, ez z hza hzb]
    · rw [ez p hpa hpb, hp, ea]
    · rw [ez q hqa hqb, hq, ez d had.symm hbd.symm]
  exact ⟨key k1, fun x y hxy => key (k2 x y hxy)⟩

end Abstract

/-- The terminal vertices linked to `v₀` are closed under `M`. -/
theorem reach_mate (M : PerfMatching (Start (Fin (m + 1)))) {v₀ : ℕ}
    (x : Start (Fin (m + 1)))
    (h : ReflTransGen (Linked (product Bs) (tlab m) M L) v₀ (tlab m L (M.mate x))) :
    ReflTransGen (Linked (product Bs) (tlab m) M L) v₀ (tlab m L x) :=
  h.tail (linked_of_conn (Conn.mate M _ x)).symm

end Eppdc.Short
