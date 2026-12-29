module

public import Eppdc.Matchings
public import Eppdc.MatchingsExtra

/-!
# Exchanges relative to an exterior matching (Lemmas `cor:exchange` and `A2:reduce`)

A family of arms enters through the function `t : S → ℕ` that gives the terminal vertices.

* `Conn M t x y`: the ports `x` and `y` lie in the same component of `Γ(A(t), M)`.
* `Improves`: if `x` and `y` lie in different components, then another member of the set keeps
  all connections and connects `x` with `y`.
* `improves_of_exchange`: an exchange improves; this is the step in the proof of `lem:exchange`.
* `exists_conn_of_improves`: the maximality argument of `lem:exchange`, in which two terminal
  vertices may also be linked by `Γ(A(t), M)` itself.  This takes the place of the contraction of
  fixed pairs in Lemma `A2:reduce`.
* `conn_mono_of_linked`: the step that takes the place of `lem:link`.
-/

@[expose] public section

namespace Eppdc.Short

variable {S : Type*}

/-- The ports `x` and `y` are connected by steps between ports with the same terminal vertex and
steps along `M`. -/
def Conn (M : PerfMatching S) (t : S → ℕ) : S → S → Prop :=
  Relation.ReflTransGen fun a b => t a = t b ∨ b = M.mate a

namespace Conn

variable {M : PerfMatching S} {t : S → ℕ} {x y z : S}

theorem refl (x : S) : Conn M t x x := Relation.ReflTransGen.refl

theorem trans (h : Conn M t x y) (h' : Conn M t y z) : Conn M t x z :=
  Relation.ReflTransGen.trans h h'

theorem of_eq (h : t x = t y) : Conn M t x y := Relation.ReflTransGen.single (Or.inl h)

theorem mate (M : PerfMatching S) (t : S → ℕ) (x : S) : Conn M t x (M.mate x) :=
  Relation.ReflTransGen.single (Or.inr rfl)

theorem symm (h : Conn M t x y) : Conn M t y x := by
  induction h with
  | refl => exact refl _
  | @tail b c _ hs ih =>
    rcases hs with hs | rfl
    · exact (of_eq hs.symm).trans ih
    · refine Conn.trans ?_ ih
      have := mate M t (M.mate b)
      rwa [M.mate_mate] at this

/-- Connections are preserved if every step is. -/
theorem lift {t' : S → ℕ} (h : ∀ a b, t a = t b → Conn M t' a b) (hxy : Conn M t x y) :
    Conn M t' x y := by
  induction hxy with
  | refl => exact refl _
  | tail _ hs ih =>
    rcases hs with hs | rfl
    · exact ih.trans (h _ _ hs)
    · exact ih.trans (mate M t' _)

end Conn

theorem altReach_iff_conn {t : S → ℕ} (ht : Paired t) (M : PerfMatching S) {x y : S} :
    AltReach ht.matching.mate M.mate x y ↔ Conn M t x y := by
  constructor
  · intro h
    refine h.induct (P := fun z => Conn M t x z) (Conn.refl _) (fun a ha => ?_) fun a ha => ?_
    · exact ha.trans (Conn.of_eq (ht.apply_mate a).symm)
    · exact ha.trans (Conn.mate _ _ _)
  · intro h
    induction h with
    | refl => exact AltReach.refl _
    | tail _ hs ih =>
      refine ih.trans ?_
      rcases hs with hs | rfl
      · rcases ht.eq_iff.1 hs.symm with rfl | rfl
        · exact AltReach.refl _
        · exact AltReach.left _ _ _
      · exact AltReach.right _ _ _

/-- The step of `lem:exchange`: `t'` arises from `t` by exchanging the terminal vertices of `a` and
`b`.  If `a` and `b` are not connected for `t`, then they are for `t'`, and all connections
persist. -/
theorem conn_of_exchange [Finite S] {M : PerfMatching S} {t t' : S → ℕ} (ht : Paired t)
    (ht' : Paired t') {a b : S} (h1 : t' a = t b)
    (h3 : ∀ z, z ≠ a → z ≠ b → t' z = t z) (hab : ¬ Conn M t a b) :
    Conn M t' a b ∧ ∀ x y, Conn M t x y → Conn M t' x y := by
  have hne : t a ≠ t b := fun h => hab (Conn.of_eq h)
  have e1 := ht.apply_mate a
  have e2 := ht.apply_mate b
  have key := PerfMatching.reach_of_exchange (A := ht.matching) (A' := ht'.matching) (M := M)
    (x := a) (y := b) (by rwa [altReach_iff_conn ht]) ?_ ?_
  · simpa only [altReach_iff_conn] using key
  · intro h
    have h4 : t' (ht'.matching.mate a) = t' a := ht'.apply_mate a
    rw [h, h1] at h4
    by_cases h5 : ht.matching.mate a = b
    · rw [h5] at e1; exact hne e1.symm
    · rw [h3 _ (ht.matching.mate_ne a) h5, e1] at h4
      exact hne h4
  · intro z hz1 hz2 hz3 hz4
    refine ht'.mate_eq_iff.2 ⟨ht.matching.mate_ne z, ?_⟩
    have h4 : ht.matching.mate z ≠ a := fun h => hz2 ((ht.matching.mate_eq_iff).1 h)
    have h5 : ht.matching.mate z ≠ b := fun h => hz4 ((ht.matching.mate_eq_iff).1 h)
    rw [h3 _ h4 h5, h3 _ hz1 hz3, ht.apply_mate]

/-- The step that takes the place of `lem:link`: `t'` arises from `t` by exchanging the terminal
vertices of `c` and `d`, and two other ports `p`, `q` with these terminal vertices are connected
for `t'`.  Then all connections persist. -/
theorem conn_mono_of_linked {M : PerfMatching S} {t t' : S → ℕ} (ht : Paired t) {c d p q : S}
    (h1 : t' c = t d) (h2 : t' d = t c) (h3 : ∀ z, z ≠ c → z ≠ d → t' z = t z)
    (hpc : p ≠ c) (hpd : p ≠ d) (hqc : q ≠ c) (hqd : q ≠ d) (hp : t p = t c) (hq : t q = t d)
    (hpq : Conn M t' p q) {x y : S} (hxy : Conn M t x y) : Conn M t' x y := by
  have hc : Conn M t' c p :=
    (Conn.of_eq (by rw [h1, h3 q hqc hqd, hq])).trans hpq.symm
  have hd : Conn M t' d q := (Conn.of_eq (by rw [h2, h3 p hpc hpd, hp])).trans hpq
  have two : ∀ {u v w : S}, t u = t w → t v = t w → u ≠ w → v ≠ w → u = v := by
    intro u v w h h' hu hv
    exact (ht w).unique ⟨hu, h⟩ ⟨hv, h'⟩
  have kc : ∀ z, t z = t c → Conn M t' z p := by
    intro z hz
    by_cases h : z = c
    · rw [h]; exact hc
    · rw [two hz hp h hpc]; exact Conn.refl _
  have kd : ∀ z, t z = t d → Conn M t' z q := by
    intro z hz
    by_cases h : z = d
    · rw [h]; exact hd
    · rw [two hz hq h hqd]; exact Conn.refl _
  refine hxy.lift fun a b hab => ?_
  by_cases h4 : t a = t c
  · exact (kc a h4).trans (kc b (hab ▸ h4)).symm
  by_cases h5 : t a = t d
  · exact (kd a h5).trans (kd b (hab ▸ h5)).symm
  · refine Conn.of_eq ?_
    rw [h3 a (fun e => h4 (e ▸ rfl)) (fun e => h5 (e ▸ rfl)),
      h3 b (fun e => h4 (by rw [hab, e])) (fun e => h5 (by rw [hab, e])), hab]

section Improve

variable {ι : Type*} (𝔖 : Set ι) (t : ι → S → ℕ) (M : PerfMatching S)

/-- If `a` and `b` are not connected for `i`, then some other member of the set keeps all
connections and connects them. -/
def Improves (i : ι) (a b : S) : Prop :=
  ¬ Conn M (t i) a b → ∃ j ∈ 𝔖, Conn M (t j) a b ∧ ∀ x y, Conn M (t i) x y → Conn M (t j) x y

/-- Two terminal vertices are linked at the member `i`: a port with the one and a port with the
other are connected, or become connected after an improvement. -/
def Linked (i : ι) (u w : ℕ) : Prop :=
  ∃ a b, t i a = u ∧ t i b = w ∧ Improves 𝔖 t M i a b

variable {𝔖 t M}

theorem linked_of_conn {i : ι} {a b : S} (h : Conn M (t i) a b) :
    Linked 𝔖 t M i (t i a) (t i b) := ⟨a, b, rfl, rfl, fun hn => absurd h hn⟩

theorem Linked.symm {i : ι} {u w : ℕ} (h : Linked 𝔖 t M i u w) : Linked 𝔖 t M i w u := by
  obtain ⟨a, b, ha, hb, h⟩ := h
  refine ⟨b, a, hb, ha, fun hn => ?_⟩
  obtain ⟨j, hj, h1, h2⟩ := h fun h => hn h.symm
  exact ⟨j, hj, h1.symm, h2⟩

/-- **Lemma `lem:exchange` relative to `M`** (`cor:exchange`, `A2:reduce`): if at every member of a
nonempty set all terminal vertices are connected by links, then some member closes `M`. -/
theorem exists_conn_of_linked [Finite S] (hne : 𝔖.Nonempty)
    (h : ∀ i ∈ 𝔖, ∀ x y, Relation.ReflTransGen (Linked 𝔖 t M i) (t i x) (t i y)) :
    ∃ i ∈ 𝔖, ∀ x y, Conn M (t i) x y := by
  classical
  let N : ι → ℕ := fun i => {p : S × S | Conn M (t i) p.1 p.2}.ncard
  have hb : ∀ i, N i ≤ Nat.card (S × S) := fun i => by
    rw [← Set.ncard_univ]; exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
  obtain ⟨i, hi, hmax⟩ : ∃ i ∈ 𝔖, ∀ j ∈ 𝔖, N j ≤ N i := by
    have hP : ∃ n, ∃ i ∈ 𝔖, N i = n := ⟨_, hne.choose, hne.choose_spec, rfl⟩
    obtain ⟨i, hi, e⟩ := Nat.findGreatest_spec (P := fun n => ∃ i ∈ 𝔖, N i = n)
      (hb hne.choose) ⟨_, hne.choose_spec, rfl⟩
    exact ⟨i, hi, fun j hj => e ▸ Nat.le_findGreatest (hb j) ⟨j, hj, rfl⟩⟩
  refine ⟨i, hi, fun x y => ?_⟩
  have step : ∀ a b, Improves 𝔖 t M i a b → Conn M (t i) a b := by
    intro a b hab
    by_contra hn
    obtain ⟨j, hj, h1, h2⟩ := hab hn
    refine absurd (hmax j hj) (not_le.2 (Set.ncard_lt_ncard ?_ (Set.toFinite _)))
    exact ⟨fun p hp => h2 _ _ hp, fun hsub => hn (hsub (show (a, b) ∈ _ from h1))⟩
  have key : ∀ u w, Relation.ReflTransGen (Linked 𝔖 t M i) u w → ∀ x y, t i x = u → t i y = w →
      Conn M (t i) x y := by
    intro u w huw
    induction huw with
    | refl => intro x y hx hy; exact Conn.of_eq (hx.trans hy.symm)
    | tail _ hs ih =>
      intro x y hx hy
      obtain ⟨a, b, ha, hb, hab⟩ := hs
      exact ((ih x a hx ha).trans (step a b hab)).trans (Conn.of_eq (hb.trans hy.symm))
  exact key _ _ (h i hi x y) x y rfl rfl

end Improve

end Eppdc.Short
