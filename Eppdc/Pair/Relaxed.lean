module

public import Eppdc.Pair.KFour

/-!
# Relaxed arms at contacts

Lemma `pair:relaxed`: the properties of the words that feed the contact starts in the schemes of
the proofs of Lemma `lem:pair` and Lemma `lem:kfour`.

* `PairScheme.fedOK`, `KFourScheme.fedOK`: part (i); the fields of `FedOK` say that the old
  vertices of a word that ends at the contact `c` are `c` and contacts smaller than `c`, and that
  its start is `a⁻`, `b⁻` or `d⁺` for a contact `d < c`.
* `PairScheme.acceptsPath_first`, `KFourScheme.acceptsPath_first`: part (i), the first contact.
* `nonFinal`, `PairScheme.fed_eq_swept`, `KFourScheme.fed_eq_swept`: part (ii).
* `swept_fed_b`, `swept_fed_a`, `PairScheme.fed_b`, `PairScheme.fed_a`, `KFourScheme.fed_b`,
  `KFourScheme.fed_a`: part (iii), in a slightly more general form.
* `PairScheme.fed_odd_run`: the words in row `C₄` for the first contact of a run of odd length.
* `isFlexible_upper_pair_one_relaxed`, `isFlexible_upper_pair_two_relaxed`,
  `isFlexible_append_four_clique_relaxed`: ready-made versions of the two lemmas with one free
  start.
-/

@[expose] public section

namespace Eppdc.Pair

open Eppdc SimpleGraph

universe u

set_option linter.unusedSectionVars false

variable {V : Type u}

/-! ### The words that the sweep produces -/

section Swept

variable {nv : Bool → V} {κ : V → Option Bool} {l : List V} {c : V}

theorem sweep_q_of_exclusive_a (d : Bool) {m : List V} (h : ∀ x ∈ m, κ x = some false) :
    ∀ (seen : Bool) (s : State V), (sweep nv κ d seen s m).q = s.q := by
  induction m with
  | nil => exact fun _ _ => rfl
  | cons x m ih =>
    intro seen s
    rw [sweep_cons_some (h x List.mem_cons_self), ih fun y hy => h y (List.mem_cons_of_mem _ hy)]
    rfl

theorem sweep_p_of_exclusive_b (d : Bool) {m : List V} (h : ∀ x ∈ m, κ x = some true) :
    ∀ (seen : Bool) (s : State V), (sweep nv κ d seen s m).p = s.p := by
  induction m with
  | nil => exact fun _ _ => rfl
  | cons x m ih =>
    intro seen s
    rw [sweep_cons_some (h x List.mem_cons_self), ih fun y hy => h y (List.mem_cons_of_mem _ hy)]
    rfl

/-- If all smaller contacts are exclusive to `a`, and the contact `c` is exclusive to `b`, or it is
common, not the first contact, and the next exclusive contact is exclusive to `b`, then the sweep
feeds `c⁺` from `b⁻` with the word `bc`. -/
theorem swept_fed_b (nv : Bool → V) (d : Bool) {m₁ m₂ : List V} (h : ∀ x ∈ m₁, κ x = some false)
    (hc : κ c = some true ∨ (κ c = none ∧ m₁ ≠ [] ∧ nextKind κ d m₂ = true)) :
    (⟨c, (nv true, false), [nv true, c]⟩ : Fed V) ∈ (swept nv κ d (m₁ ++ c :: m₂)).fed := by
  rw [swept, sweep_append]
  have hq := sweep_q_of_exclusive_a (nv := nv) (nextKind κ d (c :: m₂)) h false (State.init nv)
  rcases hc with hc | ⟨hc, hne, hn⟩
  · rw [sweep_cons_some hc]
    refine fed_subset_sweep _ _ _ _ _ _ ?_
    refine List.mem_cons.2 (Or.inl ?_)
    rw [State.swap_p, hq]; rfl
  · have hs : seenA κ m₁ = true := by
      obtain ⟨x, m, rfl⟩ := List.exists_cons_of_ne_nil hne
      rw [seenA_cons, h x List.mem_cons_self]; rfl
    rw [sweep_cons_none hc, hs, hn]
    refine fed_subset_sweep _ _ _ _ _ _ ?_
    refine List.mem_cons.2 (Or.inl ?_)
    rw [State.swap_p, hq]; rfl

/-- If all smaller contacts are exclusive to `b` and the contact `c` is adjacent to `a`, then the
sweep feeds `c⁺` from `a⁻` with the word `ac`. -/
theorem swept_fed_a (nv : Bool → V) (d : Bool) {m₁ m₂ : List V} (h : ∀ x ∈ m₁, κ x = some true)
    (hc : κ c ≠ some true) :
    (⟨c, (nv false, false), [nv false, c]⟩ : Fed V) ∈ (swept nv κ d (m₁ ++ c :: m₂)).fed := by
  rw [swept, sweep_append]
  have hp := sweep_p_of_exclusive_b (nv := nv) (nextKind κ d (c :: m₂)) h false (State.init nv)
  have hs : seenA κ m₁ = false := by
    rw [seenA, List.any_eq_false]
    intro x hx
    rw [h x hx]; decide
  cases hk : κ c with
  | none =>
    rw [sweep_cons_none hk, hs]
    refine fed_subset_sweep _ _ _ _ _ _ ?_
    refine List.mem_cons.2 (Or.inl ?_)
    rw [hp]; rfl
  | some j =>
    cases j with
    | true => exact absurd hk hc
    | false =>
      rw [sweep_cons_some hk]
      refine fed_subset_sweep _ _ _ _ _ _ ?_
      refine List.mem_cons.2 (Or.inl ?_)
      rw [hp]; rfl

theorem fed_subset_commons (nv : Bool → V) (r : List V) : ∀ s : State V,
    s.fed ⊆ (s.commons nv r).fed := by
  induction r with
  | nil => exact fun s _ h => h
  | cons c r ih => exact fun s => List.Subset.trans (List.subset_cons_self _ _) (ih (s.common nv c))

theorem swept_trunk_subset (nv : Bool → V) (κ : V → Option Bool) (l₀ : List V) :
    (swept nv κ true (trunk κ l₀)).fed ⊆ (swept nv κ true l₀).fed := by
  conv_rhs => rw [← trunk_append_run κ l₀, swept, sweep_append, nextKind_of_common _ run_common]
  exact fed_subset_sweep _ _ _ _ _ _

theorem swept_concat_subset (nv : Bool → V) {h : V} (hh : κ h = some true) (l₀ : List V) :
    (swept nv κ true l₀).fed ⊆ (swept nv κ true (l₀ ++ [h])).fed := by
  conv_rhs => rw [swept, sweep_append, nextKind_cons_some hh]
  exact fed_subset_sweep _ _ _ _ _ _

end Swept

/-! ### Final contacts -/

/-- The contacts that are not final, in increasing order, for the schemes of Lemma `lem:pair`: all
contacts but the last one, if it is exclusive to `a`; the contacts up to the greatest exclusive
contact smaller than the last contact, if this is exclusive to `b`; the contacts up to the greatest
exclusive contact smaller than the penultimate contact, if the last contact is common. -/
def nonFinal (κ : V → Option Bool) (l : List V) : List V :=
  match l.getLast?.map κ with
  | some (some false) => l.dropLast
  | some (some true) => trunk κ l.dropLast
  | _ => trunk κ l.dropLast.dropLast

/-- The kind of the first exclusive contact after the contacts that are not final. -/
def nonFinalDir (κ : V → Option Bool) (l : List V) : Bool :=
  !(l.getLast?.map κ == some (some false))

section NonFinal

variable {κ : V → Option Bool} {l₀ : List V} {h i c : V}

theorem nonFinal_a (hi : κ i = some false) : nonFinal κ (l₀ ++ [i]) = l₀ := by
  simp [nonFinal, hi]

theorem nonFinal_b (hi : κ i = some true) : nonFinal κ (l₀ ++ [i]) = trunk κ l₀ := by
  simp [nonFinal, hi]

theorem nonFinal_c (hi : κ i = none) : nonFinal κ (l₀ ++ [h, i]) = trunk κ l₀ := by
  have e : l₀ ++ [h, i] = (l₀ ++ [h]) ++ [i] := by simp
  rw [e]
  simp only [nonFinal, List.getLast?_append, List.getLast?_singleton, Option.some_or,
    Option.map_some, hi, List.dropLast_concat]

theorem nonFinalDir_a (hi : κ i = some false) : nonFinalDir κ (l₀ ++ [i]) = false := by
  simp [nonFinalDir, hi]

theorem nonFinalDir_b (hi : κ i = some true) : nonFinalDir κ (l₀ ++ [i]) = true := by
  simp [nonFinalDir, hi]

theorem nonFinalDir_c (hi : κ i = none) : nonFinalDir κ (l₀ ++ [h, i]) = true := by
  have e : l₀ ++ [h, i] = (l₀ ++ [h]) ++ [i] := by simp
  rw [e]
  simp [nonFinalDir, hi]

theorem mem_trunk (hc : c ∈ l₀) (hk : κ c ≠ none) : c ∈ trunk κ l₀ := by
  rw [← trunk_append_run κ l₀] at hc
  exact (List.mem_append.1 hc).resolve_right fun h => hk (run_common c h)

theorem nonFinal_prefix (κ : V → Option Bool) (l : List V) : ∃ m, l = nonFinal κ l ++ m := by
  have h1 : ∀ l : List V, ∃ m, l = l.dropLast ++ m := fun l =>
    (List.dropLast_prefix l).imp fun _ h => h.symm
  have h2 : ∀ l : List V, ∃ m, l = trunk κ l ++ m := fun l => ⟨_, (trunk_append_run κ l).symm⟩
  have h3 : ∀ {l m : List V}, (∃ x, l = m ++ x) → ∀ {n}, (∃ x, m = n ++ x) → ∃ x, l = n ++ x := by
    rintro l m ⟨x, rfl⟩ n ⟨y, rfl⟩
    exact ⟨y ++ x, by simp⟩
  unfold nonFinal
  split
  · exact h1 l
  · exact h3 (h1 l) (h2 _)
  · exact h3 (h3 (h1 l) (h1 _)) (h2 _)

end NonFinal

/-- **Lemma `pair:relaxed` (ii)** for Lemma `lem:pair`: the words that the sweep produces for the
contacts that are not final belong to all schemes of the proof. -/
theorem PairScheme.swept_subset {nv : Bool → V} {κ : V → Option Bool} {l : List V} {W : Scheme V}
    (hW : PairScheme nv κ l W) :
    (swept nv κ (nonFinalDir κ l) (nonFinal κ l)).fed ⊆ W.fed := by
  have cs : ∀ {f : Fed V} {L M : List (Fed V)}, L ⊆ M → L ⊆ f :: M := fun h =>
    List.Subset.trans h (List.subset_cons_self _ _)
  cases hW with
  | A₁ hl hi => subst hl; rw [nonFinal_a hi, nonFinalDir_a hi]; exact cs fun _ h => h
  | A₂ hl hi => subst hl; rw [nonFinal_a hi, nonFinalDir_a hi]; exact cs fun _ h => h
  | A₃ hl hi => subst hl; rw [nonFinal_a hi, nonFinalDir_a hi]; exact cs fun _ h => h
  | A₄ hl hi => subst hl; rw [nonFinal_a hi, nonFinalDir_a hi]; exact cs fun _ h => h
  | B₁ hl hi => subst hl; rw [nonFinal_b hi, nonFinalDir_b hi]; exact cs (swept_trunk_subset _ _ _)
  | B₂ hl hi => subst hl; rw [nonFinal_b hi, nonFinalDir_b hi]; exact cs (swept_trunk_subset _ _ _)
  | B₃ hl hi => subst hl; rw [nonFinal_b hi, nonFinalDir_b hi]; exact cs (swept_trunk_subset _ _ _)
  | B₄ hl hi => subst hl; rw [nonFinal_b hi, nonFinalDir_b hi]; exact cs (swept_trunk_subset _ _ _)
  | B₅ hl hi =>
    subst hl; rw [nonFinal_b hi, nonFinalDir_b hi]
    exact cs (fed_subset_commons _ _ _)
  | C₁ hl hh hi =>
    subst hl; rw [nonFinal_c hi, nonFinalDir_c hi]
    exact cs ((swept_trunk_subset _ _ _).trans (swept_concat_subset _ hh _))
  | C₂ hl hh hi =>
    subst hl; rw [nonFinal_c hi, nonFinalDir_c hi]
    exact cs ((swept_trunk_subset _ _ _).trans (swept_concat_subset _ hh _))
  | C₃ hl hh hi =>
    subst hl; rw [nonFinal_c hi, nonFinalDir_c hi]
    exact cs ((swept_trunk_subset _ _ _).trans (swept_concat_subset _ hh _))
  | @C₄ l₀ h i hl hh hi =>
    subst hl; rw [nonFinal_c hi, nonFinalDir_c hi]
    refine cs (cs ?_)
    unfold State.doubledRun
    split_ifs
    · exact fed_subset_commons nv _ ((swept nv κ true (trunk κ l₀)).cross nv)
    · exact fed_subset_commons nv _ ((swept nv κ true (trunk κ l₀)).swap.cross nv)

/-- **Lemma `pair:relaxed` (ii)** for Lemma `lem:kfour`: only the last contact is final. -/
theorem KFourScheme.swept_subset {vt : Fin 4 → V} {κ : V → Option Bool} {l : List V}
    {W : Scheme V} (hW : KFourScheme vt κ l W) :
    (swept (newPair (vt 0) (vt 3)) κ true l.dropLast).fed ⊆ W.fed := by
  cases hW with
  | one r hl hz => subst hl; rw [List.dropLast_concat]; exact List.subset_cons_self _ _
  | two r hl hz => subst hl; rw [List.dropLast_concat]; exact List.subset_cons_self _ _

variable [DecidableEq V] {E : OGraph V} {W₀ : Finset V} {hW₀ : W₀ ⊆ E.verts} {nv : Bool → V}
  {vt : Fin 4 → V} {κ : V → Option Bool} {l : List V} {c : V} {W : Scheme V} {f : Fed V}
  {free : Set (Start V)} {𝔖 : Set (Start V → List V)}

namespace PairScheme

theorem isScheme (H : PairSetup E W₀ nv κ l) (h2 : OnlyTwo E W₀ nv) (hseen : seenA κ l = true)
    (hW : PairScheme nv κ l W) : IsScheme E W₀ W := (hW.row H hseen).isScheme H h2

/-- **Lemma `pair:relaxed` (i)** for Lemma `lem:pair`. -/
theorem fedOK (H : PairSetup E W₀ nv κ l) (hseen : seenA κ l = true) (hW : PairScheme nv κ l W)
    (hf : f ∈ W.fed) : FedOK E nv l f := (hW.row H hseen).fedOK f hf

/-- **Lemma `pair:relaxed` (ii)** for Lemma `lem:pair`: if the contact `c` is not final, then `c⁺`
is fed in all schemes by the word that the sweep produces. -/
theorem fed_eq_swept (H : PairSetup E W₀ nv κ l) (h2 : OnlyTwo E W₀ nv) (hseen : seenA κ l = true)
    (hW : PairScheme nv κ l W) (hf : f ∈ W.fed) {g : Fed V}
    (hg : g ∈ (swept nv κ (nonFinalDir κ l) (nonFinal κ l)).fed) (e : f.target = g.target) :
    f = g := (hW.isScheme H h2 hseen).fed_eq_of_target hf (hW.swept_subset hg) e

end PairScheme

namespace KFourScheme

/-- **Lemma `pair:relaxed` (i)** for Lemma `lem:kfour`. -/
theorem fedOK (H : FourSetup E W₀ vt κ l) (hseen : seenA κ l = true) (hW : KFourScheme vt κ l W)
    (hf : f ∈ W.fed) : FedOK E (newPair (vt 0) (vt 3)) l f := by
  obtain ⟨s, z, r, rfl, h⟩ := hW.state H hseen
  exact (h.inv.hfed f hf).of_reverse

/-- **Lemma `pair:relaxed` (ii)** for Lemma `lem:kfour`: if the contact `c` is not the last one, then
`c⁺` is fed in all schemes by the word that the sweep produces. -/
theorem fed_eq_swept (H : FourSetup E W₀ vt κ l) (hseen : seenA κ l = true)
    (hW : KFourScheme vt κ l W) (hf : f ∈ W.fed) {g : Fed V}
    (hg : g ∈ (swept (newPair (vt 0) (vt 3)) κ true l.dropLast).fed) (e : f.target = g.target) :
    f = g := (hW.isScheme H hseen).fed_eq_of_target hf (hW.swept_subset hg) e

end KFourScheme

/-! ### Acceptance -/

/-- A word at a negative start of a new vertex whose only old vertex is the contact `c` accepts
every path of `D` with first vertex `c`. -/
theorem acceptsPath_of_only_target (hsch : IsScheme E W₀ W)
    (hlt : ∀ u ∈ W₀, ∀ r ∈ E.verts, r ∉ W₀ → E.rank u < E.rank r) (hnv : ∀ j, nv j ∉ W₀)
    (hf : f ∈ W.fed) (hs : f.start.2 = false)
    (hw : ∀ u ∈ f.word, (∃ j, u = nv j) ∨ u = f.target) {Q : List V}
    (hQ : IsPathFrom (E.sub W₀ hW₀) f.target Q) : AcceptsPath E f Q :=
  hsch.acceptsPath_of_negative (hW₀ := hW₀) hlt hf hs (fun u hu huW => (hw u hu).resolve_left
    fun ⟨j, e⟩ => hnv j (e ▸ huW)) hQ

/-- The word that feeds the first contact begins at `a⁻` or `b⁻` and contains no other old
vertex. -/
theorem FedOK.first (h : FedOK E nv l f) (hmin : ∀ c ∈ l, E.rank f.target ≤ E.rank c) :
    f.start.2 = false ∧ ∀ u ∈ f.word, (∃ j, u = nv j) ∨ u = f.target := by
  constructor
  · rcases h.start with ⟨j, e⟩ | ⟨d, hd, hlt, _⟩
    · rw [e]
    · exact absurd hlt (not_lt.2 (hmin d hd))
  · intro u hu
    rcases h.old u hu with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h.2 (not_lt.2 (hmin u h.1))

/-- **Lemma `pair:relaxed` (i)**, the first contact, for Lemma `lem:pair`: every path of `D` whose
first vertex is the first contact `c` is accepted at `c⁺` by all the schemes. -/
theorem PairScheme.acceptsPath_first (H : PairSetup E W₀ nv κ l) (h2 : OnlyTwo E W₀ nv)
    (hseen : seenA κ l = true) (hW : PairScheme nv κ l W) (hf : f ∈ W.fed)
    (hmin : ∀ c ∈ l, E.rank f.target ≤ E.rank c) {Q : List V}
    (hQ : IsPathFrom (E.sub W₀ hW₀) f.target Q) : AcceptsPath E f Q :=
  have h := (hW.fedOK H hseen hf).first hmin
  acceptsPath_of_only_target (hW.isScheme H h2 hseen) H.old_lt H.new_notMem hf h.1 h.2 hQ

/-- **Lemma `pair:relaxed` (i)**, the first contact, for Lemma `lem:kfour`. -/
theorem KFourScheme.acceptsPath_first (H : FourSetup E W₀ vt κ l)
    (hseen : seenA κ l = true) (hW : KFourScheme vt κ l W) (hf : f ∈ W.fed)
    (hmin : ∀ c ∈ l, E.rank f.target ≤ E.rank c) {Q : List V}
    (hQ : IsPathFrom (E.sub W₀ hW₀) f.target Q) : AcceptsPath E f Q :=
  have h := (hW.fedOK H hseen hf).first hmin
  acceptsPath_of_only_target (hW.isScheme H hseen) H.pair.old_lt H.pair.new_notMem hf h.1 h.2 hQ

/-- **Lemma `pair:relaxed` (iii)**, first assertion, for Lemma `lem:pair`: if `c` is not final and
exclusive to `b` and all smaller contacts are exclusive to `a`, then `c⁺` is fed by `b⁻` with the
word `bc`.  The same holds if `c` is common and not the first contact and the next exclusive
contact is exclusive to `b`. -/
theorem PairScheme.fed_b (H : PairSetup E W₀ nv κ l) (h2 : OnlyTwo E W₀ nv)
    (hseen : seenA κ l = true) (hW : PairScheme nv κ l W) (hf : f ∈ W.fed) {m₁ m₂ : List V}
    (hl : nonFinal κ l = m₁ ++ f.target :: m₂) (h : ∀ x ∈ m₁, κ x = some false)
    (hc : κ f.target = some true ∨
      (κ f.target = none ∧ m₁ ≠ [] ∧ nextKind κ (nonFinalDir κ l) m₂ = true)) :
    f = ⟨f.target, (nv true, false), [nv true, f.target]⟩ :=
  hW.fed_eq_swept H h2 hseen hf (hl ▸ swept_fed_b nv _ h hc) rfl

/-- **Lemma `pair:relaxed` (iii)**, second assertion, for Lemma `lem:pair`: if `c` is not final and
adjacent to `a` and all smaller contacts are exclusive to `b`, then `c⁺` is fed by `a⁻` with the
word `ac`. -/
theorem PairScheme.fed_a (H : PairSetup E W₀ nv κ l) (h2 : OnlyTwo E W₀ nv)
    (hseen : seenA κ l = true) (hW : PairScheme nv κ l W) (hf : f ∈ W.fed) {m₁ m₂ : List V}
    (hl : nonFinal κ l = m₁ ++ f.target :: m₂) (h : ∀ x ∈ m₁, κ x = some true)
    (hc : κ f.target ≠ some true) :
    f = ⟨f.target, (nv false, false), [nv false, f.target]⟩ :=
  hW.fed_eq_swept H h2 hseen hf (hl ▸ swept_fed_a nv _ h hc) rfl

/-- **Lemma `pair:relaxed` (iii)**, first assertion, for Lemma `lem:kfour`; `y` and `x` take the
places of `a` and `b`. -/
theorem KFourScheme.fed_b (H : FourSetup E W₀ vt κ l)
    (hseen : seenA κ l = true) (hW : KFourScheme vt κ l W) (hf : f ∈ W.fed) {m₁ m₂ : List V}
    (hl : l.dropLast = m₁ ++ f.target :: m₂) (h : ∀ x ∈ m₁, κ x = some false)
    (hc : κ f.target = some true ∨
      (κ f.target = none ∧ m₁ ≠ [] ∧ nextKind κ true m₂ = true)) :
    f = ⟨f.target, (vt 3, false), [vt 3, f.target]⟩ :=
  hW.fed_eq_swept H hseen hf (hl ▸ swept_fed_b (newPair (vt 0) (vt 3)) _ h hc) rfl

/-- **Lemma `pair:relaxed` (iii)**, second assertion, for Lemma `lem:kfour`. -/
theorem KFourScheme.fed_a (H : FourSetup E W₀ vt κ l)
    (hseen : seenA κ l = true) (hW : KFourScheme vt κ l W) (hf : f ∈ W.fed) {m₁ m₂ : List V}
    (hl : l.dropLast = m₁ ++ f.target :: m₂) (h : ∀ x ∈ m₁, κ x = some true)
    (hc : κ f.target ≠ some true) :
    f = ⟨f.target, (vt 0, false), [vt 0, f.target]⟩ :=
  hW.fed_eq_swept H hseen hf (hl ▸ swept_fed_a (newPair (vt 0) (vt 3)) _ h hc) rfl

/-- The final common contacts in situation (ii).  Let the contacts be `m₁, c, r, h, i`, where all
contacts of `m₁` are exclusive to `a`, the contacts `c, r` are common and their number is odd, `h`
is exclusive to `b` and `i` is common.  Then `c⁺` is fed in all schemes from `b⁻`, with the word
`bc` or `bac`. -/
theorem PairScheme.fed_odd_run (H : PairSetup E W₀ nv κ l) (h2 : OnlyTwo E W₀ nv)
    (hW : PairScheme nv κ l W) (hf : f ∈ W.fed) {m₁ r : List V} {h i : V}
    (hl : l = m₁ ++ f.target :: r ++ [h, i]) (hm : ∀ x ∈ m₁, κ x = some false) (hne : m₁ ≠ [])
    (hc : κ f.target = none) (hr : ∀ x ∈ r, κ x = none) (hodd : r.length % 2 = 0)
    (hh : κ h = some true) (hi : κ i = none) :
    f = ⟨f.target, (nv true, false), [nv true, f.target]⟩ ∨
      f = ⟨f.target, (nv true, false), [nv true, nv false, f.target]⟩ := by
  have hseen : seenA κ l = true := by
    obtain ⟨x, m, rfl⟩ := List.exists_cons_of_ne_nil hne
    rw [hl, List.cons_append, List.cons_append, seenA_cons, hm x List.mem_cons_self]; rfl
  have hsch := hW.isScheme H h2 hseen
  have hlast : ∀ {l' : List V} {j : V}, l = l' ++ [j] → l' = m₁ ++ f.target :: r ++ [h] ∧ j = i := by
    intro l' j e
    have : l' ++ [j] = (m₁ ++ f.target :: r ++ [h]) ++ [i] := by rw [← e, hl]; simp
    have := List.append_inj' this rfl
    exact ⟨this.1, by simpa using this.2⟩
  have hlast2 : ∀ {l' : List V} {j k : V}, l = l' ++ [j, k] → l' = m₁ ++ f.target :: r := by
    intro l' j k e
    exact (List.append_inj' (e.symm.trans hl) rfl).1
  have hsw : (⟨f.target, (nv true, false), [nv true, f.target]⟩ : Fed V) ∈
      (swept nv κ true ((m₁ ++ f.target :: r) ++ [h])).fed := by
    have := swept_fed_b (c := f.target) nv true (m₁ := m₁) (m₂ := r ++ [h]) hm
      (Or.inr ⟨hc, hne, by rw [nextKind_append, nextKind_cons_some hh, nextKind_of_common _ hr]⟩)
    simpa using this
  have key : ∀ {g : Fed V}, g ∈ W.fed → f.target = g.target → f = g := fun hg e =>
    hsch.fed_eq_of_target hf hg e
  cases hW with
  | A₁ hl' hi' => rw [(hlast hl').2, hi] at hi'; cases hi'
  | A₂ hl' hi' => rw [(hlast hl').2, hi] at hi'; cases hi'
  | A₃ hl' hi' => rw [(hlast hl').2, hi] at hi'; cases hi'
  | A₄ hl' hi' => rw [(hlast hl').2, hi] at hi'; cases hi'
  | B₁ hl' hi' => rw [(hlast hl').2, hi] at hi'; cases hi'
  | B₂ hl' hi' => rw [(hlast hl').2, hi] at hi'; cases hi'
  | B₃ hl' hi' => rw [(hlast hl').2, hi] at hi'; cases hi'
  | B₄ hl' hi' => rw [(hlast hl').2, hi] at hi'; cases hi'
  | B₅ hl' hi' => rw [(hlast hl').2, hi] at hi'; cases hi'
  | C₁ hl' hh' hi' =>
    refine Or.inl (key (List.mem_cons_of_mem _ ?_) rfl)
    have : ∀ {l' : List V} {j k : V}, l = l' ++ [j, k] → j = h := fun e => by
      simpa using (List.cons.inj (List.append_inj' (e.symm.trans hl) rfl).2).1
    rw [hlast2 hl', this hl']; exact hsw
  | C₂ hl' hh' hi' =>
    refine Or.inl (key (List.mem_cons_of_mem _ ?_) rfl)
    have : ∀ {l' : List V} {j k : V}, l = l' ++ [j, k] → j = h := fun e => by
      simpa using (List.cons.inj (List.append_inj' (e.symm.trans hl) rfl).2).1
    rw [hlast2 hl', this hl']; exact hsw
  | C₃ hl' hh' hi' =>
    refine Or.inl (key (List.mem_cons_of_mem _ ?_) rfl)
    have : ∀ {l' : List V} {j k : V}, l = l' ++ [j, k] → j = h := fun e => by
      simpa using (List.cons.inj (List.append_inj' (e.symm.trans hl) rfl).2).1
    rw [hlast2 hl', this hl']; exact hsw
  | @C₄ l₀ h' i' hl' hh' hi' =>
    refine Or.inr (key (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)) rfl)
    have e := hlast2 hl'
    have hcr : ∀ x ∈ f.target :: r, (fun c => κ c == none) x = true := by
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · simp [hc]
      · simp [hr x hx]
    obtain ⟨m, x, hmx⟩ : ∃ m x, m₁ = m ++ [x] := by
      rcases List.eq_nil_or_concat m₁ with h | ⟨m, x, h⟩
      · exact absurd h hne
      · exact ⟨m, x, by rw [h, List.concat_eq_append]⟩
    have ht : ∀ r : List V, (∀ x ∈ r, κ x = none) → trunk κ (m₁ ++ r) = m₁ := by
      intro r hr
      induction r using List.reverseRecOn with
      | nil =>
        rw [List.append_nil, hmx, trunk, List.rdropWhile_concat_neg]
        rw [hm x (by simp [hmx])]; simp
      | append_singleton r y ih =>
        rw [← List.append_assoc, trunk, List.rdropWhile_concat_pos _ _ _ (by simp [hr y (by simp)])]
        exact ih fun x hx => hr x (by simp [hx])
    have ht1 : trunk κ l₀ = m₁ := by
      rw [e]; exact ht _ fun x hx => by simpa using hcr x hx
    have hr1 : run κ l₀ = f.target :: r := by
      have := trunk_append_run κ l₀
      rw [ht1] at this
      exact List.append_cancel_left (this.trans e)
    unfold State.doubledRun
    rw [ht1, hr1, ite_eq_right (by rw [List.length_cons]; omega)]
    refine fed_subset_commons nv r _ (List.mem_cons.2 (Or.inl ?_))
    have hq := sweep_q_of_exclusive_a (nv := nv) true hm false (State.init nv)
    simp only [State.cross, State.swap_p, swept, hq]
    rfl

/-! ### Ready-made versions with one free start -/

theorem exists_split_of_mem (r : V → ℤ) {l : List V} (hl : l.Pairwise fun u v => r u < r v)
    {c : V} (hc : c ∈ l) : ∃ m₁ m₂, l = m₁ ++ c :: m₂ ∧ ∀ x ∈ m₁, r x < r c := by
  obtain ⟨m₁, m₂, rfl⟩ := List.append_of_mem hc
  exact ⟨m₁, m₂, rfl, fun x hx => (List.pairwise_append.1 hl).2.2 x hx c List.mem_cons_self⟩

/-- A sufficient condition for the contact `c` to be fed by a word that accepts every path of `D`
with first vertex `c`: it is the first contact, or it is exclusive to `b` and all smaller contacts
are exclusive to `a`, or it is adjacent to `a` and all smaller contacts are exclusive to `b`.  If `c`
is common, the last alternative requires `P`. -/
def FreeContact (E : OGraph V) (W₀ : Finset V) (a b : V) (P : Prop) (c : V) : Prop :=
  ContactOf E W₀ a b c ∧
    ((∀ d, ContactOf E W₀ a b d → E.rank c ≤ E.rank d) ∨
      (ExclusiveTo E W₀ b a c ∧ ∀ d, ContactOf E W₀ a b d → E.rank d < E.rank c →
        ExclusiveTo E W₀ a b d) ∨
      ((ExclusiveTo E W₀ a b c ∨ (CommonContact E W₀ a b c ∧ P)) ∧
        ∀ d, ContactOf E W₀ a b d → E.rank d < E.rank c → ExclusiveTo E W₀ b a d))

theorem free_facts {a b : V} (H : PairSetup E W₀ (newPair a b) κ l)
    {free : Set (Start V)} (hfree : free = {(c, true)}) (hc : ContactOf E W₀ a b c) :
    ∀ s ∈ free, s ∈ (E.sub W₀ hW₀).starts → s.2 = true ∧ IsContact E W₀ s.1 := by
  subst hfree
  rintro s rfl _
  refine ⟨rfl, hc.1, ?_⟩
  rcases hc.2 with h | h
  · exact ⟨a, H.new_notMem false, h⟩
  · exact ⟨b, H.new_notMem true, h⟩

/-- A free contact that is not final, or that is the first contact, accepts every path in all the
schemes of Lemma `lem:pair`. -/
theorem acceptsPath_of_freeContact {a b : V} {P : Prop}
    (H : PairSetup E W₀ (newPair a b) (kindOf E a b) l)
    (h2 : OnlyTwo E W₀ (newPair a b)) (hmem : ∀ c, c ∈ l ↔ ContactOf E W₀ a b c)
    (hseen : seenA (kindOf E a b) l = true) (hc : FreeContact E W₀ a b P c)
    (hnf : (∀ d, ContactOf E W₀ a b d → E.rank c ≤ E.rank d) ∨ c ∈ nonFinal (kindOf E a b) l)
    (hW : PairScheme (newPair a b) (kindOf E a b) l W) (hf : f ∈ W.fed) (hfc : f.target = c)
    {Q : List V} (hQ : IsPathFrom (E.sub W₀ hW₀) c Q) : AcceptsPath E f Q := by
  subst hfc
  have hsch := hW.isScheme H h2 hseen
  have first : (∀ d, ContactOf E W₀ a b d → E.rank f.target ≤ E.rank d) → AcceptsPath E f Q :=
    fun h => hW.acceptsPath_first H h2 hseen hf (fun d hd => h d ((hmem d).1 hd)) hQ
  rcases hnf with h | hnf
  · exact first h
  obtain ⟨m, hm⟩ := nonFinal_prefix (kindOf E a b) l
  have hs : (nonFinal (kindOf E a b) l).Pairwise fun u v => E.rank u < E.rank v :=
    (List.pairwise_append.1 (hm ▸ H.sorted)).1
  obtain ⟨m₁, m₂, e, hlt⟩ := exists_split_of_mem E.rank hs hnf
  have hm₁ : ∀ x ∈ m₁, ContactOf E W₀ a b x := fun x hx =>
    (hmem x).1 (by rw [hm, e]; simp [hx])
  rcases hc.2 with h | ⟨h, h'⟩ | ⟨h, h'⟩
  · exact first h
  · have := hW.fed_b H h2 hseen hf e (fun x hx => kindOf_eq_false (h' x (hm₁ x hx) (hlt x hx)))
      (Or.inl (kindOf_eq_true h))
    refine acceptsPath_of_only_target (nv := newPair a b) hsch H.old_lt H.new_notMem hf
      (by rw [this]) (fun u hu => ?_) hQ
    rw [this] at hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    exact hu.imp (fun e => ⟨_, e⟩) id
  · have := hW.fed_a H h2 hseen hf e (fun x hx => kindOf_eq_true (h' x (hm₁ x hx) (hlt x hx)))
      (by
        rcases h with h | h
        · rw [kindOf_eq_false h]; decide
        · rw [kindOf_eq_none h.1]; decide)
    refine acceptsPath_of_only_target (nv := newPair a b) hsch H.old_lt H.new_notMem hf
      (by rw [this]) (fun u hu => ?_) hQ
    rw [this] at hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    exact hu.imp (fun e => ⟨_, e⟩) id

section Final

variable {a b : V}

/-- **Lemma `lem:pair` (i) with a relaxed arm.**  In Lemma `lem:pair` (i) the flexibility of `D` can
be replaced by the existence of a flexible set of relaxed systems on `D` in which the path at `c⁺`
is an arbitrary path with first vertex `c`, if `c` is the first contact, or if `c` is not the last
contact `i` and one of the following holds: `c` is exclusive to `b` and all smaller contacts are
exclusive to `a`; `c` is exclusive to `a`, or common with `i` exclusive to `a`, and all smaller
contacts are exclusive to `b`. -/
theorem isFlexible_upper_pair_one_relaxed (ha : a ∈ E.verts) (hb : b ∈ E.verts)
    (hab : E.graph.Adj a b) (hlt : E.rank a < E.rank b)
    (htop : ∀ v ∈ E.verts, v ≠ a → v ≠ b → E.rank v < E.rank a)
    (h1 : ∃ c, ExclusiveTo E (E.verts \ {a, b}) a b c) {i : V}
    (hi : IsLastContact E (E.verts \ {a, b}) a b i)
    (hie : ExclusiveTo E (E.verts \ {a, b}) a b i ∨ ExclusiveTo E (E.verts \ {a, b}) b a i)
    (hc : FreeContact E (E.verts \ {a, b}) a b (ExclusiveTo E (E.verts \ {a, b}) a b i) c)
    (hci : (∀ d, ContactOf E (E.verts \ {a, b}) a b d → E.rank c ≤ E.rank d) ∨ c ≠ i)
    (h𝔖 : RelaxedFlexibleSet (E.sub (E.verts \ {a, b}) Finset.sdiff_subset) {(c, true)} 𝔖) :
    IsFlexible E := by
  obtain ⟨⟨l, H, hmem⟩, h2⟩ := pair_facts ha hb hab hlt htop
  have hseen := seenA_kindOf hmem h1
  refine isFlexible_of_pairScheme H h2 (Or.inl (situationOne_of H hmem h1 hi hie))
    (free_facts H rfl hc.1) h𝔖 fun W hW f hf hx σ hσ => ?_
  have hfc : f.target = c := (Prod.mk.inj hx).1
  have hQ := (hW.isScheme H h2 hseen).rel_path (h𝔖.1 σ hσ) hf
  refine acceptsPath_of_freeContact H h2 hmem hseen hc ?_ hW hf hfc (by rw [← hfc]; exact hQ)
  rcases hci with h | hci
  · exact Or.inl h
  by_cases hfirst : ∀ d, ContactOf E (E.verts \ {a, b}) a b d → E.rank c ≤ E.rank d
  · exact Or.inl hfirst
  refine Or.inr ?_
  obtain ⟨l₀, hl⟩ := eq_concat_of_max H.sorted ((hmem i).2 hi.1)
    fun c hc hci => hi.2 c ((hmem c).1 hc) hci
  have hcl : c ∈ l₀ := by
    have := (hmem c).2 hc.1
    rw [hl] at this
    simpa [hci] using this
  rcases hie with h | h
  · rw [hl, nonFinal_a (kindOf_eq_false h)]; exact hcl
  · rw [hl, nonFinal_b (kindOf_eq_true h)]
    refine mem_trunk hcl ?_
    rcases hc.2 with h' | ⟨h', _⟩ | ⟨h' | h', _⟩
    · exact absurd h' hfirst
    · rw [kindOf_eq_true h']; decide
    · rw [kindOf_eq_false h']; decide
    · exact absurd h.2.1 h'.2.2.2

/-- **Lemma `lem:pair` (ii) with a relaxed arm.**  In Lemma `lem:pair` (ii) the flexibility of `D`
can be replaced by the existence of a flexible set of relaxed systems on `D` in which the path at
`c⁺` is an arbitrary path with first vertex `c`, if `c` is the first contact, or if `c` is exclusive,
is not the penultimate contact `h`, and all smaller contacts are exclusive to the other vertex. -/
theorem isFlexible_upper_pair_two_relaxed (ha : a ∈ E.verts) (hb : b ∈ E.verts)
    (hab : E.graph.Adj a b) (hlt : E.rank a < E.rank b)
    (htop : ∀ v ∈ E.verts, v ≠ a → v ≠ b → E.rank v < E.rank a)
    (h1 : ∃ c, ExclusiveTo E (E.verts \ {a, b}) a b c) {h i : V}
    (hi : IsLastContact E (E.verts \ {a, b}) a b i)
    (hic : CommonContact E (E.verts \ {a, b}) a b i)
    (hh : IsPenultimateContact E (E.verts \ {a, b}) a b h)
    (hhe : ExclusiveTo E (E.verts \ {a, b}) b a h)
    (hc : FreeContact E (E.verts \ {a, b}) a b False c)
    (hch : (∀ d, ContactOf E (E.verts \ {a, b}) a b d → E.rank c ≤ E.rank d) ∨ c ≠ h)
    (h𝔖 : RelaxedFlexibleSet (E.sub (E.verts \ {a, b}) Finset.sdiff_subset) {(c, true)} 𝔖) :
    IsFlexible E := by
  obtain ⟨⟨l, H, hmem⟩, h2⟩ := pair_facts ha hb hab hlt htop
  have hseen := seenA_kindOf hmem h1
  have hsit := situationTwo_of H hmem h1 hi hic hh hhe
  refine isFlexible_of_pairScheme H h2 (Or.inr hsit)
    (free_facts H rfl hc.1) h𝔖 fun W hW f hf hx σ hσ => ?_
  have hfc : f.target = c := (Prod.mk.inj hx).1
  have hQ := (hW.isScheme H h2 hseen).rel_path (h𝔖.1 σ hσ) hf
  refine acceptsPath_of_freeContact H h2 hmem hseen hc ?_ hW hf hfc (by rw [← hfc]; exact hQ)
  rcases hch with h' | hch
  · exact Or.inl h'
  by_cases hfirst : ∀ d, ContactOf E (E.verts \ {a, b}) a b d → E.rank c ≤ E.rank d
  · exact Or.inl hfirst
  refine Or.inr ?_
  have hk : kindOf E a b c ≠ none := by
    rcases hc.2 with h' | ⟨h', _⟩ | ⟨h' | h', _⟩
    · exact absurd h' hfirst
    · rw [kindOf_eq_true h']; decide
    · rw [kindOf_eq_false h']; decide
    · exact h'.2.elim
  obtain ⟨l₀, h', i', hl, hh', hi'⟩ := hsit.2
  -- the last two contacts are `h` and `i`
  have hs := List.pairwise_append.1 (hl ▸ H.sorted)
  have hh'i' : E.rank h' < E.rank i' := by simpa using hs.2.1
  have hi'l : ContactOf E (E.verts \ {a, b}) a b i' := (hmem i').1 (by simp [hl])
  have hh'l : ContactOf E (E.verts \ {a, b}) a b h' := (hmem h').1 (by simp [hl])
  have hle : ∀ d ∈ l, d = i' ∨ E.rank d ≤ E.rank h' := by
    intro d hd
    rw [hl] at hd
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with hd | rfl | rfl
    · exact Or.inr (hs.2.2 d hd h' (by simp)).le
    · exact Or.inr le_rfl
    · exact Or.inl rfl
  have hii : i = i' := by
    by_contra hne
    have h3 := hi.2 i' hi'l (Ne.symm hne)
    rcases hle i ((hmem i).2 hi.1) with h4 | h4
    · exact hne h4
    · omega
  have hhh : h = h' := by
    obtain ⟨hhc, i₂, hi₂, hhi, hmax⟩ := hh
    have hi₂' : i₂ = i := by
      by_contra hne
      have h3 := hi.2 i₂ hi₂.1 hne
      have h4 := hi₂.2 i hi.1 (Ne.symm hne)
      omega
    by_contra hne
    have h3 := hmax h' hh'l (by rw [hi₂', hii]; rintro rfl; exact lt_irrefl _ hh'i') (Ne.symm hne)
    rcases hle h ((hmem h).2 hhc) with h4 | h4
    · exact hhi (by rw [h4, hi₂', hii])
    · omega
  have hcl : c ∈ l₀ := by
    have := (hmem c).2 hc.1
    rw [hl] at this
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with h3 | h3 | h3
    · exact h3
    · exact absurd (h3.trans hhh.symm) hch
    · rw [h3, hi'] at hk; exact absurd rfl hk
  rw [hl, nonFinal_c hi']
  exact mem_trunk hcl hk

variable {y x : V}

/-- **Lemma `lem:kfour` with a relaxed arm.**  In Lemma `lem:kfour` the flexibility of `D` can be
replaced by the existence of a flexible set of relaxed systems on `D` in which the path at `c⁺` is an
arbitrary path with first vertex `c`, if `c` is the first contact, or if `c` is not the last contact
`z` and one of the following holds: `c` is exclusive to `x` and all smaller contacts are exclusive to
`y`; `c` is adjacent to `y` and all smaller contacts are exclusive to `x`. -/
theorem isFlexible_append_four_clique_relaxed (hy : y ∈ E.verts) (ha : a ∈ E.verts)
    (hb : b ∈ E.verts)
    (hx : x ∈ E.verts) (hya : E.rank y < E.rank a) (hab : E.rank a < E.rank b)
    (hbx : E.rank b < E.rank x)
    (htop : ∀ v ∈ E.verts, v ≠ y → v ≠ a → v ≠ b → v ≠ x → E.rank v < E.rank y)
    (aya : E.graph.Adj y a) (ayb : E.graph.Adj y b) (ayx : E.graph.Adj y x)
    (aab : E.graph.Adj a b) (aax : E.graph.Adj a x) (abx : E.graph.Adj b x)
    (hmid : ∀ v ∈ E.verts \ {y, a, b, x}, ¬ E.graph.Adj v a ∧ ¬ E.graph.Adj v b)
    (h1 : ∃ c, ExclusiveTo E (E.verts \ {y, a, b, x}) y x c) {z : V}
    (hz : IsLastContact E (E.verts \ {y, a, b, x}) y x z)
    (hze : ExclusiveTo E (E.verts \ {y, a, b, x}) x y z)
    (hc : FreeContact E (E.verts \ {y, a, b, x}) y x True c)
    (hcz : (∀ d, ContactOf E (E.verts \ {y, a, b, x}) y x d → E.rank c ≤ E.rank d) ∨ c ≠ z)
    (h𝔖 : RelaxedFlexibleSet (E.sub (E.verts \ {y, a, b, x}) Finset.sdiff_subset) {(c, true)} 𝔖) :
    IsFlexible E := by
  obtain ⟨l, H, hmem⟩ := exists_fourSetup hy ha hb hx hya hab hbx htop aya ayb ayx aab aax abx hmid
  have hseen := seenA_kindOf hmem h1
  refine isFlexible_of_kfourScheme H (situationFour_of H.pair hmem h1 hz hze)
    (free_facts H.pair rfl hc.1) h𝔖 fun W hW f hf hx σ hσ => ?_
  obtain rfl : f.target = c := (Prod.mk.inj hx).1
  have hsch := hW.isScheme H hseen
  have hQ := hsch.rel_path (h𝔖.1 σ hσ) hf
  by_cases hfirst : ∀ d, ContactOf E (E.verts \ {y, a, b, x}) y x d → E.rank f.target ≤ E.rank d
  · exact hW.acceptsPath_first H hseen hf (fun d hd => hfirst d ((hmem d).1 hd)) hQ
  have hcz := hcz.resolve_left hfirst
  obtain ⟨l₀, hl⟩ := eq_concat_of_max H.pair.sorted ((hmem z).2 hz.1)
    fun c hc hci => hz.2 c ((hmem c).1 hc) hci
  have hd : l.dropLast = l₀ := by rw [hl, List.dropLast_concat]
  have hcl : f.target ∈ l₀ := by
    have := (hmem f.target).2 hc.1
    rw [hl] at this
    simpa [hcz] using this
  obtain ⟨m₁, m₂, e, hlt⟩ := exists_split_of_mem E.rank
    (List.pairwise_append.1 (hl ▸ H.pair.sorted)).1 hcl
  have hm₁ : ∀ u ∈ m₁, ContactOf E (E.verts \ {y, a, b, x}) y x u := fun u hu =>
    (hmem u).1 (by rw [hl, e]; simp [hu])
  rcases hc.2 with h | ⟨h, h'⟩ | ⟨h, h'⟩
  · exact absurd h hfirst
  · have := hW.fed_b H hseen hf (hd.trans e)
      (fun u hu => kindOf_eq_false (h' u (hm₁ u hu) (hlt u hu))) (Or.inl (kindOf_eq_true h))
    refine acceptsPath_of_only_target (nv := newPair y x) hsch H.pair.old_lt H.pair.new_notMem hf
      (by rw [this]) (fun u hu => ?_) hQ
    rw [this] at hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    exact hu.imp (fun e => ⟨true, e⟩) id
  · have := hW.fed_a H hseen hf (hd.trans e)
      (fun u hu => kindOf_eq_true (h' u (hm₁ u hu) (hlt u hu)))
      (by
        rcases h with h | h
        · rw [kindOf_eq_false h]; decide
        · rw [kindOf_eq_none h.1]; decide)
    refine acceptsPath_of_only_target (nv := newPair y x) hsch H.pair.old_lt H.pair.new_notMem hf
      (by rw [this]) (fun u hu => ?_) hQ
    rw [this] at hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    exact hu.imp (fun e => ⟨false, e⟩) id

end Final

end Eppdc.Pair
