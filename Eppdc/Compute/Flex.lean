module

public import Eppdc.Compute.Checker
public import Eppdc.Matchings.SmallPorts
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Tactic.Common
public import Mathlib.Tactic.Ring

/-!
# Soundness of the test for flexibility

`flexB_sound`: if `flexB k u S L = true` and every member of `L` encodes a perfect matching of the
ports `u :: S`, then every perfect matching of these ports is closed by a member of `L`.
The recursion contracts the pair of the first port; `closesOn_of_contract` is the statement that
the contraction of a common pair of the exterior matching reflects "closes".
-/

@[expose] public section

namespace Eppdc.Compute

/-- `f` is a perfect matching of the ports in the list `S`. -/
def GoodOn (f : ℕ → ℕ) (S : List ℕ) : Prop := ∀ p ∈ S, f p ∈ S ∧ f (f p) = p ∧ f p ≠ p

/-- `f` closes `m` on the ports in the list `S`. -/
def ClosesOn (f m : ℕ → ℕ) (S : List ℕ) : Prop := ∀ x ∈ S, ∀ y ∈ S, AltReach f m x y

/-- The contraction of the pair `{u, v}` in the matching `f`. -/
def contractF (f : ℕ → ℕ) (u v x : ℕ) : ℕ :=
  if x = f u then f v else if x = f v then f u else f x

section Contract

variable {f g m : ℕ → ℕ} {u v : ℕ} {S S' : List ℕ}

theorem GoodOn.congr (h : GoodOn f S) (hfg : ∀ x ∈ S, g x = f x) : GoodOn g S := by
  intro p hp
  obtain ⟨h1, h2, h3⟩ := h p hp
  rw [hfg p hp, hfg _ h1]
  exact ⟨h1, h2, h3⟩

theorem ClosesOn.congr (h : ClosesOn f m S) (hf : GoodOn f S) (hm : GoodOn m S)
    (hfg : ∀ x ∈ S, g x = f x) : ClosesOn g m S := by
  intro x hx y hy
  refine ((h x hx y hy).induct (P := fun z => z ∈ S ∧ AltReach g m x z) ⟨hx, .refl _⟩ ?_ ?_).2
  · rintro a ⟨ha, hr⟩
    refine ⟨(hf a ha).1, ?_⟩
    rw [← hfg a ha]
    exact hr.trans (.left _ _ _)
  · rintro a ⟨ha, hr⟩
    exact ⟨(hm a ha).1, hr.trans (.right _ _ _)⟩

theorem GoodOn.contract (hf : GoodOn f S) (hu : u ∈ S) (hv : v ∈ S)
    (huv : u ≠ v) (hne : f u ≠ v) (hS : ∀ x, x ∈ S' ↔ x ∈ S ∧ x ≠ u ∧ x ≠ v) : GoodOn (contractF f u v) S' := by
  obtain ⟨u1, u2, u3⟩ := hf u hu
  obtain ⟨v1, v2, v3⟩ := hf v hv
  have hvu : f v ≠ u := fun h => hne (by rw [← h, v2])
  have huv' : f u ≠ f v := fun h' => huv (by rw [← u2, h', v2])
  intro p hp
  obtain ⟨hpS, hpu, hpv⟩ := (hS p).1 hp
  obtain ⟨p1, p2, p3⟩ := hf p hpS
  by_cases h1 : p = f u
  · subst h1
    have e1 : contractF f u v (f u) = f v := by simp [contractF]
    have e2 : contractF f u v (f v) = f u := by
      unfold contractF; split_ifs with h <;> simp_all
    rw [e1, e2]
    exact ⟨(hS _).2 ⟨v1, hvu, v3⟩, rfl, fun h => huv' h.symm⟩
  by_cases h2 : p = f v
  · subst h2
    have e2 : contractF f u v (f v) = f u := by
      unfold contractF; split_ifs with h <;> simp_all
    have e1 : contractF f u v (f u) = f v := by simp [contractF]
    rw [e2, e1]
    exact ⟨(hS _).2 ⟨u1, u3, hne⟩, rfl, fun h => h1 h.symm⟩
  · have e : contractF f u v p = f p := by simp [contractF, h1, h2]
    have hpu' : f p ≠ u := fun h => h1 (by rw [← h, p2])
    have hpv' : f p ≠ v := fun h => h2 (by rw [← h, p2])
    have h3 : f p ≠ f u := fun h => hpu (by rw [← p2, h, u2])
    have h4 : f p ≠ f v := fun h => hpv (by rw [← p2, h, v2])
    have e' : contractF f u v (f p) = p := by simp [contractF, h3, h4, p2]
    rw [e, e']
    exact ⟨(hS _).2 ⟨p1, hpu', hpv'⟩, rfl, p3⟩

/-- The rest of a perfect matching without the pair `{u, m u}`. -/
theorem GoodOn.erase (hm : GoodOn m S) (hu : u ∈ S)
    (hS : ∀ x, x ∈ S' ↔ x ∈ S ∧ x ≠ u ∧ x ≠ m u) : GoodOn m S' := by
  intro p hp
  obtain ⟨hpS, hpu, hpv⟩ := (hS p).1 hp
  obtain ⟨p1, p2, p3⟩ := hm p hpS
  refine ⟨(hS _).2 ⟨p1, fun h => hpv (by rw [← h, p2]), fun h => hpu ?_⟩, p2, p3⟩
  rw [← p2, h, (hm u hu).2.1]

/-- If the contraction of the pair `{u, m u}` in `f` closes the rest of `m`, then `f` closes `m`. -/
theorem closesOn_of_contract (hf : GoodOn f S) (hm : GoodOn m S) (hu : u ∈ S) (hne : f u ≠ m u)
    (hS : ∀ x, x ∈ S' ↔ x ∈ S ∧ x ≠ u ∧ x ≠ m u) (h : ClosesOn (contractF f u (m u)) m S') :
    ClosesOn f m S := by
  have hv := (hm u hu).1
  have hf' := hf.contract hu hv (hm u hu).2.2.symm hne hS
  have hm' := hm.erase hu hS
  obtain ⟨u1, u2, u3⟩ := hf u hu
  obtain ⟨v1, v2, v3⟩ := hf _ hv
  have key : ∀ x ∈ S', ∀ y ∈ S', AltReach f m x y := by
    intro x hx y hy
    refine ((h x hx y hy).induct (P := fun z => z ∈ S' ∧ AltReach f m x z) ⟨hx, .refl _⟩ ?_ ?_).2
    · rintro a ⟨ha, hr⟩
      refine ⟨(hf' a ha).1, hr.trans ?_⟩
      unfold contractF
      split_ifs with h1 h2
      · subst h1
        have s1 := AltReach.left f m (f u)
        rw [u2] at s1
        exact (s1.trans (.right _ _ _)).trans (.left _ _ _)
      · subst h2
        have s1 := AltReach.left f m (f (m u))
        rw [v2] at s1
        have s2 := AltReach.right f m (m u)
        rw [(hm u hu).2.1] at s2
        exact (s1.trans s2).trans (.left _ _ _)
      · exact .left _ _ _
    · rintro a ⟨ha, hr⟩
      exact ⟨(hm' a ha).1, hr.trans (.right _ _ _)⟩
  have base : ∀ x ∈ S, ∃ x' ∈ S', AltReach f m x x' ∧ AltReach f m x' x := by
    intro x hx
    by_cases hx' : x ∈ S'
    · exact ⟨x, hx', .refl _, .refl _⟩
    have hfx : f x ∈ S' := by
      have : x = u ∨ x = m u := by
        by_contra hc
        push Not at hc
        exact hx' ((hS x).2 ⟨hx, hc.1, hc.2⟩)
      rcases this with rfl | rfl
      · exact (hS _).2 ⟨u1, u3, hne⟩
      · exact (hS _).2 ⟨v1, fun h => hne (by rw [← v2, h]), v3⟩
    refine ⟨f x, hfx, .left _ _ _, ?_⟩
    have := AltReach.left f m (f x)
    rwa [(hf x hx).2.1] at this
  intro x hx y hy
  obtain ⟨x', hx', h1, -⟩ := base x hx
  obtain ⟨y', hy', -, h2⟩ := base y hy
  exact (h1.trans (key x' hx' y' hy')).trans h2

/-- On six ports two matchings without a common pair close each other (`finite:six` (i)). -/
theorem closesOn_of_length_six (hf : GoodOn f S) (hm : GoodOn m S) (hnd : S.Nodup)
    (h : S.length = 6) (hne : ∀ x ∈ S, f x ≠ m x) : ClosesOn f m S := by
  classical
  let A : PerfMatching {x // x ∈ S} :=
    { mate := fun x => ⟨f x.1, (hf x.1 x.2).1⟩
      mate_mate := fun x => Subtype.ext (hf x.1 x.2).2.1
      mate_ne := fun x h => (hf x.1 x.2).2.2 (congrArg Subtype.val h) }
  let M : PerfMatching {x // x ∈ S} :=
    { mate := fun x => ⟨m x.1, (hm x.1 x.2).1⟩
      mate_mate := fun x => Subtype.ext (hm x.1 x.2).2.1
      mate_ne := fun x h => (hm x.1 x.2).2.2 (congrArg Subtype.val h) }
  let : Fintype {x // x ∈ S} := Fintype.subtype S.toFinset fun x => List.mem_toFinset
  have hcard : Fintype.card {x // x ∈ S} = 6 := by
    rw [Fintype.subtype_card, List.toFinset_card_of_nodup hnd, h]
  have hc : A.Closes M := (PerfMatching.closes_iff_of_card_six hcard).2 fun x hx =>
    hne x.1 x.2 (congrArg Subtype.val hx)
  intro x hx y hy
  exact AltReach.lift Subtype.val (fun a => .left f m a.1) (fun a => .right f m a.1)
    (show AltReach A.mate M.mate ⟨x, hx⟩ ⟨y, hy⟩ from hc _ _)

end Contract

/-! ### Bytes -/

/-- The conditions on the numbers used as ports. -/
def IsPort (p : ℕ) : Prop := 8 ∣ p ∧ p < 256

theorem testBit_get (A p i : ℕ) : (get A p).testBit i = (A.testBit (p + i) && decide (i < 8)) := by
  have h : get A p = (A >>> p) &&& (2 ^ 8 - 1) := rfl
  rw [h, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]

theorem get_xor (A B p : ℕ) : get (Nat.xor A B) p = Nat.xor (get A p) (get B p) := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  change (get (A ^^^ B) p).testBit i = (get A p ^^^ get B p).testBit i
  simp only [testBit_get, Nat.testBit_xor]
  cases A.testBit (p + i) <;> cases B.testBit (p + i) <;> cases decide (i < 8) <;> rfl

theorem get_shiftLeft {c q p : ℕ} (hc : c < 256) (hp : 8 ∣ p) (hq : 8 ∣ q) :
    get (Nat.shiftLeft c q) p = if p = q then c else 0 := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  change (get (c <<< q) p).testBit i = _
  have big : ∀ j, 8 ≤ j → c.testBit j = false := fun j hj =>
    Nat.testBit_lt_two_pow (hc.trans_le (Nat.pow_le_pow_right (by norm_num) hj : 2 ^ 8 ≤ 2 ^ j))
  rw [testBit_get, Nat.testBit_shiftLeft]
  split_ifs with h
  · subst h
    by_cases hi : i < 8
    · simp [hi]
    · simp [hi, big i (by omega)]
  · rw [Nat.zero_testBit]
    by_cases hi : i < 8
    · by_cases h1 : q ≤ p + i
      · rw [big (p + i - q) (by omega)]; simp
      · simp [h1]
    · simp [hi]

theorem get_contractAux {A u v p : ℕ} (hu : IsPort u) (hv : IsPort v) (ha : IsPort (get A u))
    (hb : IsPort (get A v)) (hp : IsPort p) (hab : get A u ≠ get A v)
    (h1 : get A (get A u) = u) (h2 : get A (get A v) = v) :
    get (contractAux A u v (get A u) (get A v)) p = contractF (get A) u v p := by
  have lt : ∀ {x y : ℕ}, IsPort x → IsPort y → Nat.xor x y < 256 := fun hx hy =>
    Nat.xor_lt_two_pow (n := 8) hx.2 hy.2
  unfold contractAux contractF
  rw [get_xor, get_xor, get_shiftLeft (lt hu hb) hp.1 ha.1, get_shiftLeft (lt hv ha) hp.1 hb.1]
  have x0 : ∀ x : ℕ, Nat.xor x 0 = x := Nat.xor_zero
  have xx : ∀ x y : ℕ, Nat.xor x (Nat.xor x y) = y := fun x y => by
    change x ^^^ (x ^^^ y) = y
    rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  by_cases e1 : p = get A u
  · rw [ite_eq_left e1, ite_eq_left e1, ite_eq_right (by rw [e1]; exact hab), x0, e1, h1, xx]
  · by_cases e2 : p = get A v
    · rw [ite_eq_right e1, ite_eq_right e1, ite_eq_left e2, ite_eq_left e2, x0, e2, h2, xx]
    · rw [ite_eq_right e1, ite_eq_right e1, ite_eq_right e2, ite_eq_right e2, x0, x0]

/-! ### Lists of matchings -/

theorem natBeq_false {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases h' : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true h') h

theorem boolRec_eq {β : Type} (x y : β) (b : Bool) :
    (@Bool.rec (fun _ => β) x y b) = cond b y x := by cases b <;> rfl

theorem mem_contractAll {u v B : ℕ} {L : List ℕ} : B ∈ contractAll u v L ↔
    ∃ A ∈ L, get A u ≠ v ∧ B = contractAux A u v (get A u) (get A v) := by
  induction L with
  | nil => simp [contractAll]
  | cons A L ih =>
    have e : contractAll u v (A :: L) = cond (Nat.beq (get A u) v) (contractAll u v L)
        (contractAux A u v (get A u) (get A v) :: contractAll u v L) := boolRec_eq _ _ _
    rw [e]
    by_cases h : get A u = v
    · rw [h, Nat.beq_refl]
      simpa [h] using ih
    · rw [natBeq_false h]
      simp only [Bool.cond_false, List.mem_cons, ih, exists_eq_or_imp]
      simp [h]

theorem hasDisjoint_iff {u v a b c d : ℕ} {L : List ℕ} : hasDisjoint u v a b c d L = true ↔
    ∃ A ∈ L, get A u ≠ v ∧ get A a ≠ b ∧ get A c ≠ d := by
  induction L with
  | nil => simp [hasDisjoint]
  | cons A L ih =>
    have e : hasDisjoint u v a b c d (A :: L) =
      cond (Nat.beq (get A a) b) (hasDisjoint u v a b c d L) (cond (Nat.beq (get A c) d)
        (hasDisjoint u v a b c d L) (cond (Nat.beq (get A u) v) (hasDisjoint u v a b c d L) true)) :=
      (boolRec_eq _ _ _).trans (congrArg (cond _ _) ((boolRec_eq _ _ _).trans
        (congrArg (cond _ _) (boolRec_eq _ _ _))))
    rw [e]
    simp only [List.mem_cons, exists_eq_or_imp]
    by_cases h1 : get A a = b
    · rw [h1, Nat.beq_refl]
      simpa using ih
    by_cases h2 : get A c = d
    · rw [natBeq_false h1, h2, Nat.beq_refl]
      simpa using ih
    by_cases h3 : get A u = v
    · rw [natBeq_false h1, natBeq_false h2, h3, Nat.beq_refl]
      simpa using ih
    · rw [natBeq_false h1, natBeq_false h2, natBeq_false h3]
      simp [h1, h2, h3]

theorem allSplits_nil (f : ℕ → List ℕ → Bool) (pre : List ℕ) : allSplits f pre [] = true := rfl

theorem allSplits_cons (f : ℕ → List ℕ → Bool) (pre post : List ℕ) (v : ℕ) :
    allSplits f pre (v :: post) =
      cond (f v (List.append pre post)) (allSplits f (v :: pre) post) false := rfl

theorem allSplits_sound {f : ℕ → List ℕ → Bool} {pre post : List ℕ}
    (h : allSplits f pre post = true) :
    ∀ v ∈ post, ∃ l, f v l = true ∧ (v :: l).Perm (pre ++ post) := by
  induction post generalizing pre with
  | nil => simp
  | cons w post ih =>
    rw [allSplits_cons] at h
    cases h1 : f w (List.append pre post) with
    | false => rw [h1] at h; exact absurd h (by simp)
    | true =>
      rw [h1] at h
      intro v hv
      rcases List.mem_cons.1 hv with rfl | hv
      · exact ⟨_, h1, List.perm_middle.symm⟩
      · obtain ⟨l, hl, hp⟩ := ih h v hv
        exact ⟨l, hl, hp.trans List.perm_middle.symm⟩

/-- One step of the recursion: the pair `{u, m u}` is contracted. -/
theorem step_sound {u : ℕ} {S S' L : List ℕ} {m : ℕ → ℕ} (hnd : (u :: S).Nodup)
    (hport : ∀ p ∈ u :: S, IsPort p) (hL : ∀ A ∈ L, GoodOn (get A) (u :: S))
    (hm : GoodOn m (u :: S)) (hS' : (m u :: S').Perm S) :
    (∀ B ∈ contractAll u (m u) L, GoodOn (get B) S') ∧ GoodOn m S' ∧
      ((∃ B ∈ contractAll u (m u) L, ClosesOn (get B) m S') →
        ∃ A ∈ L, ClosesOn (get A) m (u :: S)) := by
  have hu : u ∈ u :: S := by simp
  have hv := (hm u hu).1
  have hnd' : (u :: m u :: S').Nodup := (List.Perm.cons u hS').nodup_iff.2 hnd
  have hmem : ∀ x, x ∈ S' ↔ x ∈ u :: S ∧ x ≠ u ∧ x ≠ m u := by
    intro x
    rw [← (List.Perm.cons u hS').mem_iff]
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd' ⊢
    constructor
    · intro hx
      exact ⟨.inr (.inr hx), fun e => hnd'.1.2 (e ▸ hx), fun e => hnd'.2.1 (e ▸ hx)⟩
    · rintro ⟨h | h | h, h1, h2⟩
      · exact absurd h h1
      · exact absurd h h2
      · exact h
  have hm' := hm.erase hu hmem
  have agree : ∀ A ∈ L, get A u ≠ m u → ∀ x ∈ S',
      get (contractAux A u (m u) (get A u) (get A (m u))) x = contractF (get A) u (m u) x := by
    intro A hA hne x hx
    have hg := hL A hA
    refine get_contractAux (hport _ hu) (hport _ hv) (hport _ (hg u hu).1) (hport _ (hg _ hv).1)
      (hport _ ((hmem x).1 hx).1) (fun h => (hm u hu).2.2 ?_) (hg u hu).2.1 (hg _ hv).2.1
    have := congrArg (get A) h
    rw [(hg u hu).2.1, (hg _ hv).2.1] at this
    exact this.symm
  refine ⟨?_, hm', ?_⟩
  · intro B hB
    obtain ⟨A, hA, hne, rfl⟩ := mem_contractAll.1 hB
    exact ((hL A hA).contract hu hv (hm u hu).2.2.symm hne hmem).congr (agree A hA hne)
  · rintro ⟨B, hB, hc⟩
    obtain ⟨A, hA, hne, rfl⟩ := mem_contractAll.1 hB
    have hg := (hL A hA).contract hu hv (hm u hu).2.2.symm hne hmem
    refine ⟨A, hA, closesOn_of_contract (hL A hA) hm hu hne hmem ?_⟩
    exact hc.congr (hg.congr (agree A hA hne)) hm' fun x hx => (agree A hA hne x hx).symm

/-- The three perfect matchings of four ports. -/
theorem four_cases {a b c d : ℕ} {m : ℕ → ℕ} (hnd : [a, b, c, d].Nodup)
    (hg : GoodOn m [a, b, c, d]) :
    (m a = b ∧ m c = d) ∨ (m a = c ∧ m b = d) ∨ (m a = d ∧ m b = c) := by
  have ha := hg a (by simp)
  have hb := hg b (by simp)
  have hc := hg c (by simp)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnd ha hb hc
  grind

theorem leafB_sound {u v : ℕ} {S S' L : List ℕ} {m : ℕ → ℕ} (hlen : S.length = 5)
    (hnd : (u :: S).Nodup) (hL : ∀ A ∈ L, GoodOn (get A) (u :: S)) (hm : GoodOn m (u :: S))
    (hv : m u = v) (hS' : (v :: S').Perm S) (h : leafB u L v S' = true) :
    ∃ A ∈ L, ClosesOn (get A) m (u :: S) := by
  have hl := hS'.length_eq
  match S', hl with
  | [a, b, c, d], _ =>
    have hp : (u :: v :: [a, b, c, d]).Perm (u :: S) := List.Perm.cons u hS'
    have hnd' := hp.nodup_iff.2 hnd
    have hmem : ∀ x, x ∈ u :: S ↔ x = u ∨ x = v ∨ x = a ∨ x = b ∨ x = c ∨ x = d := by
      intro x; rw [← hp.mem_iff]; simp
    have hv' : m v = u := by rw [← hv]; exact (hm u (by simp)).2.1
    -- the conclusion from the three pairs of `m`
    have fin : ∀ p q r s : ℕ, m p = q → m r = s →
        (∀ x, x ∈ u :: S → x = u ∨ x = v ∨ x = p ∨ x = q ∨ x = r ∨ x = s) →
        p ∈ u :: S → r ∈ u :: S →
        hasDisjoint u v p q r s L = true → ∃ A ∈ L, ClosesOn (get A) m (u :: S) := by
      intro p q r s hpq hrs hall hp hr hd
      obtain ⟨A, hA, h1, h2, h3⟩ := hasDisjoint_iff.1 hd
      have hg := hL A hA
      refine ⟨A, hA, closesOn_of_length_six hg hm hnd (by simp [hlen]) ?_⟩
      have swap : ∀ y z : ℕ, y ∈ u :: S → m y = z → get A y ≠ z → get A z ≠ m z := by
        intro y z hy hyz hne h
        have e1 : m z = y := by rw [← hyz]; exact (hm y hy).2.1
        rw [e1] at h
        apply hne
        have hz : z ∈ u :: S := by rw [← hyz]; exact (hm y hy).1
        rw [← h]; exact (hg z hz).2.1
      intro x hx
      rcases hall x hx with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hv]; exact h1
      · exact swap u _ (by simp) hv h1
      · rw [hpq]; exact h2
      · exact swap p _ hp hpq h2
      · rw [hrs]; exact h3
      · exact swap r _ hr hrs h3
    have h' : hasDisjoint u v a b c d L = true ∧ hasDisjoint u v a c b d L = true ∧
        hasDisjoint u v a d b c L = true := by
      unfold leafB at h
      cases h1 : hasDisjoint u v a b c d L <;> cases h2 : hasDisjoint u v a c b d L <;>
        simp_all
    have hg4 : GoodOn m [a, b, c, d] := by
      refine hm.erase (u := u) (by simp) fun x => ?_
      rw [hmem, hv]
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd' ⊢
      constructor
      · intro hx
        exact ⟨.inr (.inr hx), by rintro rfl; tauto, by rintro rfl; tauto⟩
      · rintro ⟨h | h | h, h1, h2⟩
        · exact absurd h h1
        · exact absurd h h2
        · exact h
    rcases four_cases (hnd'.of_cons.of_cons) hg4 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact fin a b c d h1 h2 (fun x hx => (hmem x).1 hx)
        ((hmem a).2 (by simp)) ((hmem c).2 (by simp)) h'.1
    · exact fin a c b d h1 h2 (fun x hx => by have := (hmem x).1 hx; tauto)
        ((hmem a).2 (by simp)) ((hmem b).2 (by simp)) h'.2.1
    · exact fin a d b c h1 h2 (fun x hx => by have := (hmem x).1 hx; tauto)
        ((hmem a).2 (by simp)) ((hmem b).2 (by simp)) h'.2.2

theorem mate_mem_tail {u : ℕ} {S : List ℕ} {m : ℕ → ℕ} (hm : GoodOn m (u :: S)) : m u ∈ S := by
  have := hm u (by simp)
  exact (List.mem_cons.1 this.1).resolve_left this.2.2

/-- The recursion step of the soundness theorem. -/
theorem flexStep_sound {k u : ℕ} {S l L : List ℕ} {m : ℕ → ℕ}
    (ih : ∀ (u : ℕ) (S L : List ℕ), S.length = 2 * k + 5 → (u :: S).Nodup →
      (∀ p ∈ u :: S, IsPort p) → (∀ A ∈ L, GoodOn (get A) (u :: S)) → flexB k u S L = true →
      ∀ m : ℕ → ℕ, GoodOn m (u :: S) → ∃ A ∈ L, ClosesOn (get A) m (u :: S))
    (hlen : S.length = 2 * (k + 1) + 5) (hnd : (u :: S).Nodup)
    (hport : ∀ p ∈ u :: S, IsPort p) (hL : ∀ A ∈ L, GoodOn (get A) (u :: S))
    (hm : GoodOn m (u :: S)) (hp : (m u :: l).Perm S)
    (hl : flexStep (flexB k) u L (m u) l = true) :
    ∃ A ∈ L, ClosesOn (get A) m (u :: S) := by
  obtain ⟨h1, h2, h3⟩ := step_sound hnd hport hL hm hp
  have hlen' := hp.length_eq
  cases l with
  | nil => exact absurd hl (by simp [flexStep])
  | cons u' S'' =>
    simp only [List.length_cons] at hlen'
    have hsub : ∀ x ∈ m u :: u' :: S'', x ∈ S := fun x hx => hp.mem_iff.1 hx
    refine h3 (ih u' S'' _ (by omega) ?_ ?_ h1 hl m h2)
    · exact ((hp.nodup_iff.2 (List.nodup_cons.1 hnd).2)).of_cons
    · exact fun p hx => hport p (List.mem_cons_of_mem _ (hsub p (List.mem_cons_of_mem _ hx)))

/-- **Soundness of the test for flexibility.** -/
theorem flexB_sound (k : ℕ) : ∀ (u : ℕ) (S L : List ℕ), S.length = 2 * k + 5 → (u :: S).Nodup →
    (∀ p ∈ u :: S, IsPort p) → (∀ A ∈ L, GoodOn (get A) (u :: S)) → flexB k u S L = true →
    ∀ m : ℕ → ℕ, GoodOn m (u :: S) → ∃ A ∈ L, ClosesOn (get A) m (u :: S) := by
  induction k with
  | zero =>
    intro u S L hlen hnd hport hL h m hm
    obtain ⟨l, hl, hp⟩ := allSplits_sound (f := leafB u L) h _ (mate_mem_tail hm)
    exact leafB_sound (by omega) hnd hL hm rfl hp hl
  | succ k ih =>
    intro u S L hlen hnd hport hL h m hm
    obtain ⟨l, hl, hp⟩ := allSplits_sound (f := flexStep (flexB k) u L) h _ (mate_mem_tail hm)
    exact flexStep_sound ih hlen hnd hport hL hm hp hl

/-- Soundness of the test for flexibility up to the pair `{u, q}`. -/
theorem flexUpB_sound (k u q : ℕ) (S L : List ℕ) (hlen : S.length = 2 * (k + 1) + 5)
    (hnd : (u :: S).Nodup) (hport : ∀ p ∈ u :: S, IsPort p)
    (hL : ∀ A ∈ L, GoodOn (get A) (u :: S)) (h : flexUpB k u q S L = true)
    (m : ℕ → ℕ) (hm : GoodOn m (u :: S)) (hq : m u ≠ q) :
    ∃ A ∈ L, ClosesOn (get A) m (u :: S) := by
  obtain ⟨l, hl, hp⟩ := allSplits_sound h _ (mate_mem_tail hm)
  rw [natBeq_false hq] at hl
  exact flexStep_sound (flexB_sound k) hlen hnd hport hL hm hp hl

end Eppdc.Compute
