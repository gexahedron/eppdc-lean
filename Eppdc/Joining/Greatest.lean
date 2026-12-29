module

public import Eppdc.Joining.Continue
public import Mathlib.Data.Finset.Order

/-!
# Greatest neighbour (Lemma `lem:greatest`)

The ordered graph `E` has the vertex set `W ∪ R`, all vertices of `W` are smaller than those of
`R`, and `h ∈ W` is at least as great as every vertex of `W` with a neighbour in `R`
(`IsGreatestNbr E W R h`).

* `crossGraph E W R h`: the graph `F` of the edges between `W \ {h}` and `R`.
* `joinTail h R q σ θ`: the family `Λ` in the proof.
* `greatestJoin S h R q σ θ`: the system `Σ * Θ`; here `S` are the `F`-words, and `q ≠ h⁻` is the
  start whose arm in `Θ` ends at `h`.
* `isSystem_greatestJoin`, `sysCloses_greatestJoin`: part (i).
* `flexibleSet_of_greatest`, `isFlexible_of_greatest`: part (ii).
* `greatestJoin_lower_neg`, `greatestJoin_upper_pos`, …: the arms that are kept.
-/

@[expose] public section

namespace Eppdc.Joining

open SimpleGraph PerfMatching

universe u

variable {V : Type u} [DecidableEq V] {E : OGraph V} {W R : Finset V} {h : V}

/-- The hypotheses of Lemma `lem:greatest` on the ordered graph `E` (called `G` in the paper), the
vertex set `W` of `D`, the set `R` of appended vertices and the vertex `h`. -/
structure IsGreatestNbr (E : OGraph V) (W R : Finset V) (h : V) : Prop where
  verts_eq : E.verts = W ∪ R
  lt : ∀ w ∈ W, ∀ r ∈ R, E.rank w < E.rank r
  mem : h ∈ W
  le : ∀ w ∈ W, ∀ r ∈ R, E.graph.Adj w r → E.rank w ≤ E.rank h

namespace IsGreatestNbr

theorem lower (H : IsGreatestNbr E W R h) : W ⊆ E.verts := by
  rw [H.verts_eq]; exact Finset.subset_union_left

theorem right (H : IsGreatestNbr E W R h) : R ⊆ E.verts := by
  rw [H.verts_eq]; exact Finset.subset_union_right

theorem upper (H : IsGreatestNbr E W R h) : insert h R ⊆ E.verts :=
  Finset.insert_subset (H.lower H.mem) H.right

theorem notMem (H : IsGreatestNbr E W R h) {v : V} (hv : v ∈ W) : v ∉ R := fun h' =>
  lt_irrefl _ (H.lt v hv v h')

theorem cases (H : IsGreatestNbr E W R h) {v : V} (hv : v ∈ E.verts) : v ∈ W ∨ v ∈ R := by
  rwa [H.verts_eq, Finset.mem_union] at hv

theorem le_upper (H : IsGreatestNbr E W R h) {v : V} (hv : v ∈ insert h R) :
    E.rank h ≤ E.rank v := by
  rcases Finset.mem_insert.1 hv with rfl | hv
  · exact le_rfl
  · exact (H.lt h H.mem v hv).le

end IsGreatestNbr

/-- The graph `F` of Lemma `lem:greatest`: the edges between `W \ {h}` and `R`. -/
def crossGraph (E : OGraph V) (W R : Finset V) (h : V) : SimpleGraph V where
  Adj u v := E.graph.Adj u v ∧ ((u ∈ W ∧ u ≠ h ∧ v ∈ R) ∨ (v ∈ W ∧ v ≠ h ∧ u ∈ R))
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

omit [DecidableEq V] in
theorem crossGraph_le : crossGraph E W R h ≤ E.graph := fun _ _ h => h.1

omit [DecidableEq V] in
theorem crossGraph_adj {u v : V} : (crossGraph E W R h).Adj u v ↔
    E.graph.Adj u v ∧ ((u ∈ W ∧ u ≠ h ∧ v ∈ R) ∨ (v ∈ W ∧ v ≠ h ∧ u ∈ R)) := Iff.rfl

/-- The `F`-words of Lemma `lem:greatest`. -/
abbrev CrossWords (E : OGraph V) (W R : Finset V) (h : V) :=
  SpanWords (E.restrict (crossGraph E W R h) crossGraph_le)

/-- The family `Λ` in the proof of Lemma `lem:greatest`. -/
def joinTail (h : V) (R : Finset V) (q : Start V) (σ θ : Start V → List V) (s : Start V) :
    List V :=
  if s = q then θ q ++ (σ (h, true)).tail else if s.1 ∈ R ∨ s = (h, true) then θ s else σ s

/-- The system `Σ * Θ` of Lemma `lem:greatest`. -/
def greatestJoin (S : CrossWords E W R h) (q : Start V) (σ θ : Start V → List V) :
    Start V → List V := spanExtend S (joinTail h R q σ θ)

/-- The start `q` of `h + R` whose arm in `Θ` ends at `h`, different from `h⁻`. -/
structure IsLinkStart (E : OGraph V) (R : Finset V) (h : V) (θ : Start V → List V)
    (q : Start V) : Prop where
  mem : q.1 ∈ insert h R
  ne : q ≠ (h, false)
  last : (θ q).getLast? = some h

section Join

variable {σ θ : Start V → List V} {q s : Start V}

/-- The arm of `Θ` at `h⁻` is trivial. -/
theorem upper_arm_h (H : IsGreatestNbr E W R h) (hθ : IsSystem (E.sub (insert h R) H.upper) θ) :
    θ (h, false) = [h] := by
  refine arm_eq_singleton (hθ.arm (h, false) (by simp)) fun u hu => ?_
  have := H.le_upper hu.2.2
  simp only [signOK_false, sub_rank]; omega

/-- A link start exists. -/
theorem exists_linkStart (H : IsGreatestNbr E W R h)
    (hθ : IsSystem (E.sub (insert h R) H.upper) θ) : ∃ q, IsLinkStart E R h θ q := by
  let p : (E.sub (insert h R) H.upper).Port := ⟨(h, false), Finset.mem_insert_self _ _⟩
  refine ⟨(hθ.terminalMatching.mate p).1, (hθ.terminalMatching.mate p).2,
    fun e => hθ.terminalMatching.mate_ne p (Subtype.ext e), ?_⟩
  rw [hθ.getLast?_mate p]
  change (θ (h, false)).getLast? = _
  rw [upper_arm_h H hθ]; rfl

/-- The link start is `h⁺`, with a trivial arm, or `r⁻` for some `r ∈ R`. -/
theorem IsLinkStart.cases (H : IsGreatestNbr E W R h)
    (hθ : IsSystem (E.sub (insert h R) H.upper) θ) (hq : IsLinkStart E R h θ q) :
    (q = (h, true) ∧ θ q = [h]) ∨ ∃ r ∈ R, q = (r, false) := by
  have harm := hθ.arm q (by simpa using hq.mem)
  have hmem : h ∈ θ q := List.mem_of_getLast? hq.last
  have e := harm.eq_cons
  obtain ⟨v, ε⟩ := q
  by_cases hv : v = h
  · subst hv
    left
    obtain rfl : ε = true := by
      cases ε
      · exact absurd rfl hq.ne
      · rfl
    refine ⟨rfl, ?_⟩
    cases ht : (θ (v, true)).tail with
    | nil => rwa [ht] at e
    | cons b l =>
      have h1 : v ∈ (θ (v, true)).tail := by
        have := hq.last
        rw [e, ht, List.getLast?_cons_cons] at this
        rw [ht]; exact List.mem_of_getLast? this
      exact absurd rfl (harm.sign v h1).ne_origin
  · right
    have hR : v ∈ R := (Finset.mem_insert.1 hq.mem).resolve_left hv
    refine ⟨v, hR, ?_⟩
    cases ε
    · rfl
    · rw [e] at hmem
      have h1 := harm.sign h ((List.mem_cons.1 hmem).resolve_left fun e => hv e.symm)
      have h2 := H.lt h H.mem v hR
      simp only [signOK_true, sub_rank] at h1
      omega

theorem joinTail_q : joinTail h R q σ θ q = θ q ++ (σ (h, true)).tail := ite_eq_left rfl

theorem joinTail_upper (hs : s ≠ q) (h' : s.1 ∈ R ∨ s = (h, true)) :
    joinTail h R q σ θ s = θ s := by
  rw [joinTail, ite_eq_right hs, ite_eq_left h']

theorem ne_linkStart (H : IsGreatestNbr E W R h) (hq : IsLinkStart E R h θ q) (hs : s.1 ∈ W)
    (h' : s ≠ (h, true)) : s ≠ q := by
  rintro rfl
  rcases Finset.mem_insert.1 hq.mem with e | e
  · obtain ⟨v, ε⟩ := s
    obtain rfl : v = h := e
    cases ε
    · exact hq.ne rfl
    · exact h' rfl
  · exact H.notMem hs e

theorem joinTail_lower (H : IsGreatestNbr E W R h) (hq : IsLinkStart E R h θ q) (hs : s.1 ∈ W)
    (h' : s ≠ (h, true)) : joinTail h R q σ θ s = σ s := by
  rw [joinTail, ite_eq_right (ne_linkStart H hq hs h'), ite_eq_right]
  rintro (h1 | h1)
  · exact H.notMem hs h1
  · exact h' h1

variable (H : IsGreatestNbr E W R h) (hσ : IsSystem (E.sub W H.lower) σ)
  (hθ : IsSystem (E.sub (insert h R) H.upper) θ) (hq : IsLinkStart E R h θ q)

include H hσ hθ hq

/-- Every member of `Λ` is a path of `E` that begins at the origin of its start. -/
theorem joinTail_path (hs : s.1 ∈ E.verts) : IsPathFrom E s.1 (joinTail h R q σ θ s) := by
  have hh := hσ.arm (h, true) (by simpa using H.mem)
  by_cases h1 : s = q
  · subst h1
    have harm := hθ.arm s (by simpa using hq.mem)
    rw [joinTail_q]
    refine ⟨by rw [List.head?_append_of_ne_nil _ harm.ne_nil]; exact harm.1,
      isChain_append_of_last hq.last harm.of_sub.isChain ?_, ?_⟩
    · have := hh.of_sub.isChain
      rwa [hh.eq_cons] at this
    · have hn := hh.nodup
      rw [hh.eq_cons] at hn
      refine List.nodup_append.2 ⟨harm.nodup, (List.nodup_cons.1 hn).2, fun x hx y hy hxy => ?_⟩
      subst hxy
      have h1 := harm.mem_verts (by simpa using hq.mem) x hx
      have h2 := hh.mem_verts (by simpa using H.mem) x (List.mem_of_mem_tail hy)
      rcases Finset.mem_insert.1 h1 with rfl | h1
      · exact (List.nodup_cons.1 hn).1 hy
      · exact H.notMem h2 h1
  · by_cases h2 : s.1 ∈ R ∨ s = (h, true)
    · rw [joinTail_upper h1 h2]
      have harm := (hθ.arm s (by
        rcases h2 with h2 | h2
        · simp [h2]
        · simp [h2])).of_sub
      exact ⟨harm.1, harm.isChain, harm.nodup⟩
    · push Not at h2
      have hW := (H.cases hs).resolve_right h2.1
      rw [joinTail_lower H hq hW h2.2]
      have harm := (hσ.arm s (by simpa using hW)).of_sub
      exact ⟨harm.1, harm.isChain, harm.nodup⟩

/-- The member of `Λ` at a start with a trivial `F`-word is an arm. -/
theorem joinTail_isArm (hs : s.1 ∈ E.verts) : IsArm E s (joinTail h R q σ θ s) := by
  obtain ⟨p1, p2, p3⟩ := joinTail_path H hσ hθ hq hs
  refine ⟨p1, p2, p3, ?_⟩
  have hh := hσ.arm (h, true) (by simpa using H.mem)
  by_cases h1 : s = q
  · subst h1
    have harm := hθ.arm s (by simpa using hq.mem)
    rw [joinTail_q, List.tail_append_of_ne_nil harm.ne_nil]
    intro u hu'
    rcases List.mem_append.1 hu' with hu | hu
    · exact harm.sign u hu
    · rcases hq.cases H hθ with ⟨rfl, -⟩ | ⟨r, hr, rfl⟩
      · exact hh.sign u hu
      · rw [signOK_false]
        exact H.lt u (hh.mem_verts (by simpa using H.mem) u (List.mem_of_mem_tail hu)) r hr
  · by_cases h2 : s.1 ∈ R ∨ s = (h, true)
    · rw [joinTail_upper h1 h2]
      exact (hθ.arm s (by
        rcases h2 with h2 | h2
        · simp [h2]
        · simp [h2])).sign
    · push Not at h2
      have hW := (H.cases hs).resolve_right h2.1
      rw [joinTail_lower H hq hW h2.2]
      exact (hσ.arm s (by simpa using hW)).sign

/-- The vertices of the member of `Λ` at `r⁻`, `r ∈ R`, other than `r` are at least `h` and
smaller than `r`. -/
theorem joinTail_upper_neg {r : V} (hr : r ∈ R) :
    ∀ u ∈ (joinTail h R q σ θ (r, false)).tail, E.rank h ≤ E.rank u ∧ E.rank u < E.rank r := by
  intro u hu
  have hs := (joinTail_isArm H hσ hθ hq (s := (r, false)) (H.right hr)).sign u hu
  refine ⟨?_, by simpa using hs⟩
  have harm := hθ.arm (r, false) (by simp [hr])
  have key : u ∈ (θ (r, false)).tail → E.rank h ≤ E.rank u := fun hu =>
    H.le_upper (harm.mem_verts (by simp [hr]) u (List.mem_of_mem_tail hu))
  by_cases h1 : (r, false) = q
  · subst h1
    rw [joinTail_q, List.tail_append_of_ne_nil harm.ne_nil] at hu
    rcases List.mem_append.1 hu with hu | hu
    · exact key hu
    · have := (hσ.arm (h, true) (by simpa using H.mem)).sign u hu
      simp only [signOK_true, sub_rank] at this
      omega
  · rw [joinTail_upper h1 (Or.inl hr)] at hu
    exact key hu

/-- The paths `Π_s = W_s Λ_{π(s)}` are arms (the paragraph "Paths and signs" of the proof). -/
theorem greatestJoin_isArm (S : CrossWords E W R h) (hs : s ∈ E.starts) :
    IsArm E s (greatestJoin S q σ θ s) := by
  refine isArm_spanExtend S ⟨s, OGraph.mem_starts.1 hs⟩
    (fun s hs => (joinTail_path H hσ hθ hq (OGraph.mem_starts.1 hs)).1)
    (fun _ => joinTail_isArm H hσ hθ hq (OGraph.mem_starts.1 hs)) fun l a b hw => ?_
  obtain ⟨-, p2, p3⟩ := joinTail_path H hσ hθ hq (S.perm ⟨s, OGraph.mem_starts.1 hs⟩).2
  refine ⟨p2, p3, ?_⟩
  have hab : (crossGraph E W R h).Adj a b :=
    (S.arm ⟨s, OGraph.mem_starts.1 hs⟩).adj_of_usesEdge (by rw [hw]; exact usesEdge_append_pair)
  have key : ∀ t : E.Port, t.1.1 = b → (t.1.2 = true ↔ E.rank b < E.rank a) →
      ∀ u ∈ (joinTail h R q σ θ t.1).tail, Btw E a b u := ?_
  · exact key _ (S.eq_origin hw) (S.sign_of_last _ l a b hw)
  rintro ⟨⟨v, ε⟩, hv⟩ e1 e2 u hu
  obtain rfl : v = b := e1
  simp only at e2 hu
  rcases hab with ⟨hadj, ⟨ha, hah, hb⟩ | ⟨hb, hbh, ha⟩⟩
  · have h1 := H.lt a ha v hb
    obtain rfl : ε = false := by
      cases ε
      · rfl
      · have := e2.1 rfl; omega
    have h2 := H.le a ha v hb hadj
    have h3 := rank_ne (H.lower ha) (H.lower H.mem) hah
    have h4 := joinTail_upper_neg H hσ hθ hq hb u hu
    unfold Btw; omega
  · have h1 := H.lt v hb a ha
    obtain rfl : ε = true := e2.2 h1
    have hne : ((v, true) : Start V) ≠ (h, true) := fun e => hbh (congrArg Prod.fst e)
    simp only [joinTail_lower H hq (s := (v, true)) hb hne] at hu
    have harm := hσ.arm (v, true) (by simpa using hb)
    have h2 := harm.sign u hu
    have h3 := H.lt u (harm.mem_verts (by simpa using hb) u (List.mem_of_mem_tail hu)) a ha
    simp only [signOK_true, sub_rank] at h2
    unfold Btw; omega

omit hσ hθ hq in
/-- The identification of `(signset(h + R) \ {h⁻}) ∪ (signset(D) \ {h⁺})` with the starts of
`E`. -/
theorem linkMap_bijective : Function.Bijective
    (Sum.elim (fun x => ⟨x.1.1, H.upper x.1.2⟩) (fun y => ⟨y.1.1, H.lower y.1.2⟩) :
      LinkPorts (⟨(h, false), Finset.mem_insert_self _ _⟩ : (E.sub (insert h R) H.upper).Port)
        (⟨(h, true), H.mem⟩ : (E.sub W H.lower).Port) → E.Port) := by
  have key : ∀ (x : {x : (E.sub (insert h R) H.upper).Port //
      x ≠ ⟨(h, false), Finset.mem_insert_self _ _⟩}), x.1.1.1 ∈ R ∨ x.1.1 = (h, true) := by
    rintro ⟨⟨⟨v, ε⟩, hv⟩, hne⟩
    rcases Finset.mem_insert.1 hv with e | e
    · right
      obtain rfl : v = h := e
      cases ε
      · exact absurd rfl hne
      · rfl
    · exact Or.inl e
  have key' : ∀ (y : {y : (E.sub W H.lower).Port // y ≠ ⟨(h, true), H.mem⟩}),
      ¬ (y.1.1.1 ∈ R ∨ y.1.1 = (h, true)) := by
    rintro ⟨y, hne⟩ (h1 | h1)
    · exact H.notMem y.2 h1
    · exact hne (Subtype.ext h1)
  constructor
  · rintro (x | x) (y | y) hxy
    · exact congrArg _ (Subtype.ext (Subtype.ext (congrArg (fun z : E.Port => z.1) hxy)))
    · have e : x.1.1 = y.1.1 := congrArg (fun z : E.Port => z.1) hxy
      exact absurd (e ▸ key x) (key' y)
    · have e : x.1.1 = y.1.1 := congrArg (fun z : E.Port => z.1) hxy
      exact absurd (e ▸ key y) (key' x)
    · exact congrArg _ (Subtype.ext (Subtype.ext (congrArg (fun z : E.Port => z.1) hxy)))
  · rintro ⟨⟨v, ε⟩, hv⟩
    by_cases h1 : v ∈ R ∨ ((v, ε) : Start V) = (h, true)
    · refine ⟨Sum.inl ⟨⟨(v, ε), ?_⟩, fun e' => ?_⟩, rfl⟩
      · rcases h1 with h1 | h1
        · exact Finset.mem_insert_of_mem h1
        · obtain ⟨rfl, -⟩ := Prod.mk.inj h1
          exact Finset.mem_insert_self _ _
      · have e : ((v, ε) : Start V) = (h, false) := congrArg Subtype.val e'
        clear e'
        rcases h1 with h1 | h1
        · obtain ⟨rfl, -⟩ := Prod.mk.inj e
          exact H.notMem H.mem h1
        · cases (Prod.mk.inj (h1.symm.trans e)).2
    · push Not at h1
      exact ⟨Sum.inr ⟨⟨(v, ε), (H.cases hv).resolve_right h1.1⟩,
        fun e => h1.2 (congrArg Subtype.val e)⟩, rfl⟩

omit hσ hθ hq in
/-- The identification of the starts in Lemma `lem:greatest` (i). -/
noncomputable def linkEquiv (H : IsGreatestNbr E W R h) :
    LinkPorts (⟨(h, false), Finset.mem_insert_self _ _⟩ : (E.sub (insert h R) H.upper).Port)
      (⟨(h, true), H.mem⟩ : (E.sub W H.lower).Port) ≃ E.Port :=
  Equiv.ofBijective _ (linkMap_bijective H)

omit hσ hθ hq in
@[simp] theorem linkEquiv_inl (x) : (linkEquiv H (Sum.inl x)).1 = x.1.1 := rfl

omit hσ hθ hq in
@[simp] theorem linkEquiv_inr (y) : (linkEquiv H (Sum.inr y)).1 = y.1.1 := rfl

omit hσ hθ in
/-- `Λ` is the family of Lemma `joining:continue` with `P = Θ` and `Q = Σ`. -/
theorem joinTail_linkEquiv (z) : joinTail h R q σ θ (linkEquiv H z).1 =
    continueFamily (fun s : (E.sub (insert h R) H.upper).Port => θ s.1)
      (fun s : (E.sub W H.lower).Port => σ s.1) _ _ ⟨q, hq.mem⟩
      (θ q ++ (σ (h, true)).tail) z := by
  rcases z with x | y
  · rw [linkEquiv_inl]
    by_cases hx : x.1 = ⟨q, hq.mem⟩
    · rw [continueFamily_inl_eq x hx, hx, joinTail_q]
    · rw [continueFamily_inl_ne x hx, joinTail_upper fun e => hx (Subtype.ext e)]
      rcases Finset.mem_insert.1 x.1.2 with e | e
      · right
        by_contra hne
        refine x.2 (Subtype.ext (Prod.ext e ?_))
        by_contra h'
        exact hne (Prod.ext e (by simpa using h'))
      · exact Or.inl e
  · rw [linkEquiv_inr, continueFamily_inr,
      joinTail_lower H hq y.1.2 fun e => y.2 (Subtype.ext e)]

omit hσ in
/-- The port `q` is paired with `h⁻` in `A(Θ)`. -/
theorem mate_linkStart : (paired_of_isSystem hθ).matching.mate
    ⟨(h, false), Finset.mem_insert_self _ _⟩ = ⟨q, hq.mem⟩ := by
  rw [Paired.mate_eq_iff]
  refine ⟨fun e => hq.ne (congrArg Subtype.val e), ?_⟩
  change (θ q).getLast? = (θ (h, false)).getLast?
  rw [hq.last, upper_arm_h H hθ]; rfl

omit hθ in
/-- The last vertex of the continued arm. -/
theorem getLast?_link :
    (θ q ++ (σ (h, true)).tail).getLast? = (σ (h, true)).getLast? := by
  rw [getLast?_append_of_last hq.last,
    ← List.eq_cons_of_mem_head? (hσ.arm (h, true) (by simpa using H.mem)).1]

/-- Every edge outside `F` lies on exactly two members of `Λ`. -/
theorem joinTail_edge {u v : V} (huv : E.graph.Adj u v) (hF : ¬ (crossGraph E W R h).Adj u v) :
    (E.starts.filter fun s => UsesEdge (joinTail h R q σ θ s) u v).card = 2 := by
  rw [card_starts_filter, ← Nat.card_congr ((linkEquiv H).subtypeEquiv
    (p := fun z => UsesEdge (joinTail h R q σ θ (linkEquiv H z).1) u v) fun _ => Iff.rfl)]
  simp only [joinTail_linkEquiv H hq]
  rw [continueFamily_edge_card (P := fun s : (E.sub (insert h R) H.upper).Port => θ s.1)
    (Q := fun s : (E.sub W H.lower).Port => σ s.1) (u := h) (fun e => hq.ne (congrArg Subtype.val e))
    (upper_arm_h H hθ) (hσ.arm (h, true) (by simpa using H.mem)).1 hq.last ?_ rfl huv.ne]
  · by_cases hW : u ∈ W ∧ v ∈ W
    · have h1 := hσ.edge_twice u v ⟨huv, hW⟩
      rw [card_starts_filter] at h1
      rw [h1, natCard_subtype_eq_zero]
      intro x hx
      obtain ⟨-, h2, h3⟩ := (hθ.arm x.1 (OGraph.mem_starts.2 x.2)).adj_of_usesEdge hx
      refine huv.ne (Eq.trans (b := h) ?_ (Eq.symm ?_))
      · exact (Finset.mem_insert.1 h2).resolve_right (H.notMem hW.1)
      · exact (Finset.mem_insert.1 h3).resolve_right (H.notMem hW.2)
    · have h1 : u ∈ insert h R ∧ v ∈ insert h R := by
        obtain ⟨hu, hv⟩ := E.adj_mem huv
        rw [crossGraph_adj] at hF
        simp only [Finset.mem_insert]
        have := H.mem
        rcases H.cases hu with hu | hu <;> rcases H.cases hv with hv | hv
        · exact absurd ⟨hu, hv⟩ hW
        · by_cases e : u = h
          · exact ⟨Or.inl e, Or.inr hv⟩
          · exact absurd ⟨huv, Or.inl ⟨hu, e, hv⟩⟩ hF
        · by_cases e : v = h
          · exact ⟨Or.inr hu, Or.inl e⟩
          · exact absurd ⟨huv, Or.inr ⟨hv, e, hu⟩⟩ hF
        · exact ⟨Or.inr hu, Or.inr hv⟩
      have h2 := hθ.edge_twice u v ⟨huv, h1⟩
      rw [card_starts_filter] at h2
      rw [h2, natCard_subtype_eq_zero]
      intro x hx
      exact hW ((hσ.arm x.1 (OGraph.mem_starts.2 x.2)).adj_of_usesEdge hx).2
  · intro x hx hx'
    have h1 := (hθ.arm q (by simpa using hq.mem)).mem_verts (by simpa using hq.mem) x hx
    have h2 := (hσ.arm (h, true) (by simpa using H.mem)).mem_verts (by simpa using H.mem) x hx'
    exact (Finset.mem_insert.1 h1).resolve_right (H.notMem h2)

/-- No edge of `F` lies on a member of `Λ`. -/
theorem joinTail_cross {u v : V} (hF : (crossGraph E W R h).Adj u v) (hs : s ∈ E.starts) :
    ¬ UsesEdge (joinTail h R q σ θ s) u v := by
  have hσ' : ∀ s : Start V, s.1 ∈ W → ¬ UsesEdge (σ s) u v := fun s hs hu => by
    obtain ⟨-, h1, h2⟩ := (hσ.arm s (by simpa using hs)).adj_of_usesEdge hu
    rcases hF.2 with h3 | h3
    · exact H.notMem h2 h3.2.2
    · exact H.notMem h1 h3.2.2
  have hθ' : ∀ s : Start V, s.1 ∈ insert h R → ¬ UsesEdge (θ s) u v := fun s hs hu => by
    obtain ⟨-, h1, h2⟩ := (hθ.arm s (by simpa using hs)).adj_of_usesEdge hu
    rcases hF.2 with h3 | h3
    · exact H.notMem h3.1 ((Finset.mem_insert.1 h1).resolve_left h3.2.1)
    · exact H.notMem h3.1 ((Finset.mem_insert.1 h2).resolve_left h3.2.1)
  by_cases h1 : s = q
  · subst h1
    rw [joinTail_q, usesEdge_append_of_last hq.last,
      ← List.eq_cons_of_mem_head? (hσ.arm (h, true) (by simpa using H.mem)).1]
    rintro (h2 | h2)
    · exact hθ' _ hq.mem h2
    · exact hσ' _ H.mem h2
  · by_cases h2 : s.1 ∈ R ∨ s = (h, true)
    · rw [joinTail_upper h1 h2]
      refine hθ' _ ?_
      rcases h2 with h2 | rfl
      · exact Finset.mem_insert_of_mem h2
      · exact Finset.mem_insert_self _ _
    · push Not at h2
      have hW := (H.cases (OGraph.mem_starts.1 hs)).resolve_right h2.1
      rw [joinTail_lower H hq hW h2.2]
      exact hσ' _ hW

/-- Exactly two members of `Λ` end at every vertex. -/
theorem joinTail_term {v : V} (hv : v ∈ E.verts) :
    (E.starts.filter fun s => (joinTail h R q σ θ s).getLast? = some v).card = 2 := by
  rw [card_starts_filter, ← Nat.card_congr ((linkEquiv H).subtypeEquiv
    (p := fun z => (joinTail h R q σ θ (linkEquiv H z).1).getLast? = some v) fun _ => Iff.rfl)]
  simp only [joinTail_linkEquiv H hq]
  have key := continueFamily_last_card
    (P := fun s : (E.sub (insert h R) H.upper).Port => θ s.1)
    (Q := fun s : (E.sub W H.lower).Port => σ s.1)
    (p₁ := ⟨(h, false), Finset.mem_insert_self _ _⟩) (p₂ := ⟨(h, true), H.mem⟩)
    (q₁ := ⟨q, hq.mem⟩) (fun e => hq.ne (congrArg Subtype.val e))
    (hq.last.trans (by rw [upper_arm_h H hθ]; rfl)) (getLast?_link H hσ hq) v
  have c1 : v ∈ insert h R → Nat.card {x : (E.sub (insert h R) H.upper).Port //
      (θ x.1).getLast? = some v} = 2 := fun h' => 
    (card_starts_filter _ fun s => (θ s).getLast? = some v).symm.trans (hθ.term_twice v h')
  have c2 : v ∈ W → Nat.card {x : (E.sub W H.lower).Port // (σ x.1).getLast? = some v} = 2 :=
    fun h' =>
    (card_starts_filter _ fun s => (σ s).getLast? = some v).symm.trans (hσ.term_twice v h')
  have c3 : v ∉ insert h R → Nat.card {x : (E.sub (insert h R) H.upper).Port //
      (θ x.1).getLast? = some v} = 0 := fun h' => natCard_subtype_eq_zero fun x hx =>
    h' ((hθ.arm x.1 (OGraph.mem_starts.2 x.2)).mem_verts x.2 v (List.mem_of_getLast? hx))
  have c4 : v ∉ W → Nat.card {x : (E.sub W H.lower).Port // (σ x.1).getLast? = some v} = 0 :=
    fun h' => natCard_subtype_eq_zero fun x hx =>
    h' ((hσ.arm x.1 (OGraph.mem_starts.2 x.2)).mem_verts x.2 v (List.mem_of_getLast? hx))
  have c5 : Nat.card {_b : Bool // (θ (h, false)).getLast? = some v} = if v = h then 2 else 0 := by
    rw [upper_arm_h H hθ]
    split_ifs with e
    · subst e; simp
    · exact natCard_subtype_eq_zero fun _ h' => e (by simpa using h'.symm)
  simp only [c5] at key
  by_cases e : v = h
  · subst e
    rw [c1 (Finset.mem_insert_self _ _), c2 H.mem, ite_eq_left rfl] at key
    omega
  · rw [ite_eq_right e] at key
    rcases H.cases hv with hv | hv
    · rw [c2 hv, c3 fun h' => H.notMem hv ((Finset.mem_insert.1 h').resolve_left e)] at key
      omega
    · rw [c1 (Finset.mem_insert_of_mem hv), c4 fun h' => H.notMem h' hv] at key
      omega

/-- **Lemma `lem:greatest` (i) (Greatest neighbour), first part.**  `Σ * Θ` is a system. -/
theorem isSystem_greatestJoin (S : CrossWords E W R h) : IsSystem E (greatestJoin S q σ θ) :=
  isSystem_spanExtend S (fun _ hs => (joinTail_path H hσ hθ hq (OGraph.mem_starts.1 hs)).1)
    (fun _ _ huv hF => joinTail_edge H hσ hθ hq huv hF)
    (fun _ hs _ _ hF => joinTail_cross H hσ hθ hq hF hs)
    (fun _ hv => joinTail_term H hσ hθ hq hv) fun _ hs => greatestJoin_isArm H hσ hθ hq S hs

/-- **Lemma `lem:greatest` (i), second part.**  `A(Σ * Θ)` closes `M` iff `A(Θ) ∪ A(Σ)` closes
`π(M) ∪ {{h⁻, h⁺}}`, where the starts of `E` are identified with
`(signset(h + R) \ {h⁻}) ∪ (signset(D) \ {h⁺})`. -/
theorem sysCloses_greatestJoin (S : CrossWords E W R h) (M : PerfMatching E.Port) :
    SysCloses E (greatestJoin S q σ θ) M ↔
      (hθ.terminalMatching.sum hσ.terminalMatching).Closes
        (addLink ((M.map S.perm).map (linkEquiv H).symm)) := by
  rw [greatestJoin, sysCloses_spanExtend S
    (fun _ hs => (joinTail_path H hσ hθ hq (OGraph.mem_starts.1 hs)).1)]
  have hu : ∀ (s₁ : (E.sub (insert h R) H.upper).Port) (s₂ : (E.sub W H.lower).Port),
      (θ s₁.1).getLast? = (σ s₂.1).getLast? →
        (θ s₁.1).getLast? = (θ (h, false)).getLast? := by
    intro s₁ s₂ e
    obtain ⟨v, hv, h1⟩ := hθ.exists_last s₁
    obtain ⟨v', hv', h2⟩ := hσ.exists_last s₂
    rw [h1, h2] at e
    obtain rfl : v = v' := by simpa using e
    rw [h1, upper_arm_h H hθ, (Finset.mem_insert.1 hv).resolve_right (H.notMem hv')]; rfl
  obtain ⟨hZ, hc⟩ := continueFamily_closes (paired_of_isSystem hθ) (paired_of_isSystem hσ)
    (mate_linkStart H hθ hq) (p₂ := ⟨(h, true), H.mem⟩)
    (X := θ q ++ (σ (h, true)).tail) hu (getLast?_link H hσ hq)
  rw [← paired_matching_eq hθ, ← paired_matching_eq hσ, ← hc, Paired.closes_iff,
    sysCloses_iff_famCloses]
  refine (famCloses_map (linkEquiv H).symm (fun s => ?_) (M.map S.perm)).symm
  change (continueFamily _ _ _ _ _ _ ((linkEquiv H).symm s)).getLast? = _
  rw [← joinTail_linkEquiv H hq, Equiv.apply_symm_apply]

end Join

/-- The set `{Σ * Θ : Σ ∈ 𝔖, Θ ∈ 𝔗}` of Lemma `lem:greatest` (ii). -/
def joinSet (S : CrossWords E W R h) (𝔖 𝔗 : Set (Start V → List V)) : Set (Start V → List V) :=
  {τ | ∃ σ ∈ 𝔖, ∃ θ ∈ 𝔗, ∃ q, IsLinkStart E R h θ q ∧ τ = greatestJoin S q σ θ}

/-- **Lemma `lem:greatest` (ii) (Greatest neighbour).**  If `𝔖` is a flexible set of systems on
`D` and `𝔗` is a flexible set of systems on `h + R`, then the set of the systems `Σ * Θ` is
flexible. -/
theorem flexibleSet_of_greatest (H : IsGreatestNbr E W R h) (S : CrossWords E W R h)
    {𝔖 𝔗 : Set (Start V → List V)} (h𝔖 : FlexibleSet (E.sub W H.lower) 𝔖)
    (h𝔗 : FlexibleSet (E.sub (insert h R) H.upper) 𝔗) : FlexibleSet E (joinSet S 𝔖 𝔗) := by
  constructor
  · rintro _ ⟨σ, hσ, θ, hθ, q, hq, rfl⟩
    exact isSystem_greatestJoin H (h𝔖.1 σ hσ) (h𝔗.1 θ hθ) hq S
  · intro M
    have f1 := (flexibleSet_iff h𝔖.1).1 h𝔖
    have f2 := (flexibleSet_iff h𝔗.1).1 h𝔗
    obtain ⟨_, ⟨θ, hθ, rfl⟩, _, ⟨σ, hσ, rfl⟩, hc⟩ := exists_sum_closes f2 f1 f1.nonempty
      (M := addLink ((M.map S.perm).map (linkEquiv H).symm)) ⟨_, _, addLink_mate_left _⟩
    obtain ⟨q, hq⟩ := exists_linkStart H (h𝔗.1 θ hθ)
    exact ⟨_, ⟨σ, hσ, θ, hθ, q, hq, rfl⟩,
      (sysCloses_greatestJoin H (h𝔖.1 σ hσ) (h𝔗.1 θ hθ) hq S M).2 hc⟩

/-- **Lemma `lem:greatest` (ii), the case of all systems.**  If the orders of `D` and of `h + R`
are flexible, then the order of `E` is flexible. -/
theorem isFlexible_of_greatest (H : IsGreatestNbr E W R h)
    (h₁ : IsFlexible (E.sub W H.lower)) (h₂ : IsFlexible (E.sub (insert h R) H.upper)) :
    IsFlexible E :=
  (exists_spanWords (E.restrict (crossGraph E W R h) crossGraph_le)).elim fun S =>
    (flexibleSet_of_greatest H S (isFlexible_iff_flexibleSet.1 h₁)
      (isFlexible_iff_flexibleSet.1 h₂)).isFlexible

/-- **Lemma `lem:greatest` (ii), reversed.**  The vertices of `R` are placed before those of `W`, and
`h` is the smallest vertex of `W` with a neighbour in `R` (the hypotheses are those of the lemma for
the reverse of `E`). -/
theorem isFlexible_of_greatest_reverse (H : IsGreatestNbr E.reverse W R h)
    (h₁ : IsFlexible (E.sub W H.lower)) (h₂ : IsFlexible (E.sub (insert h R) H.upper)) :
    IsFlexible E :=
  isFlexible_reverse.1 (isFlexible_of_greatest H (isFlexible_reverse.2 h₁)
    (isFlexible_reverse.2 h₂))

/-- **Lemma `lem:greatest` for two given orders.**  Let `r₁` be a flexible order of `G[W]`, and let
`h ∈ W` be at least as great as every vertex of `W` with a neighbour in `R`.  Let `r₂` be a flexible
order of `G[h + R]` with smallest vertex `h`.  Then `G[W ∪ R]` has a flexible order in which `W` is
ordered by `r₁`, `h + R` is ordered by `r₂`, and `W` precedes `R`. -/
theorem exists_flexible_concat {G : SimpleGraph V} {r₁ r₂ : V → ℤ} (hd : Disjoint W R) (hh : h ∈ W)
    (hr₁ : Set.InjOn r₁ W) (hr₂ : Set.InjOn r₂ (insert h R : Finset V))
    (hmin : ∀ x ∈ R, r₂ h < r₂ x) (hle : ∀ w ∈ W, ∀ x ∈ R, G.Adj w x → r₁ w ≤ r₁ h)
    (h₁ : IsFlexible (OGraph.induce G W r₁ hr₁))
    (h₂ : IsFlexible (OGraph.induce G (insert h R) r₂ hr₂)) :
    ∃ (r : V → ℤ) (hr : Set.InjOn r (W ∪ R : Finset V)),
      (∀ u ∈ W, r u = r₁ u) ∧
      (∀ u ∈ insert h R, ∀ v ∈ insert h R, r u < r v ↔ r₂ u < r₂ v) ∧
      (∀ w ∈ W, ∀ x ∈ R, r w < r x) ∧ IsFlexible (OGraph.induce G (W ∪ R) r hr) := by
  obtain ⟨C, hC⟩ := ((W ×ˢ R).image fun p => r₁ p.1 - r₂ p.2).exists_le
  have hC' : ∀ w ∈ W, ∀ x ∈ R, r₁ w < r₂ x + (C + 1) := fun w hw x hx => by
    have := hC _ (Finset.mem_image_of_mem _ (Finset.mk_mem_product hw hx))
    simp only at this
    omega
  let r : V → ℤ := fun v => if v ∈ W then r₁ v else r₂ v + (C + 1)
  have e1 : ∀ v ∈ W, r v = r₁ v := fun v hv => ite_eq_left hv
  have hnot : ∀ v ∈ R, v ∉ W := fun v hv hv' => Finset.disjoint_left.1 hd hv' hv
  have e2 : ∀ v ∈ R, r v = r₂ v + (C + 1) := fun v hv => ite_eq_right (hnot v hv)
  have hlt : ∀ w ∈ W, ∀ x ∈ R, r w < r x := fun w hw x hx => by
    rw [e1 w hw, e2 x hx]; exact hC' w hw x hx
  have hr : Set.InjOn r (W ∪ R : Finset V) := by
    intro u hu v hv huv
    rcases Finset.mem_union.1 (Finset.mem_coe.1 hu) with hu | hu <;>
      rcases Finset.mem_union.1 (Finset.mem_coe.1 hv) with hv | hv
    · rw [e1 u hu, e1 v hv] at huv; exact hr₁ hu hv huv
    · have := hlt u hu v hv; omega
    · have := hlt v hv u hu; omega
    · rw [e2 u hu, e2 v hv] at huv
      exact hr₂ (Finset.mem_coe.2 (Finset.mem_insert_of_mem hu))
        (Finset.mem_coe.2 (Finset.mem_insert_of_mem hv)) (by omega)
  have hiff : ∀ u ∈ insert h R, ∀ v ∈ insert h R, r u < r v ↔ r₂ u < r₂ v := by
    intro u hu v hv
    rcases Finset.mem_insert.1 hu with e | hu' <;> rcases Finset.mem_insert.1 hv with e' | hv'
    · rw [e, e']; simp
    · rw [e]; exact iff_of_true (hlt _ hh v hv') (hmin v hv')
    · rw [e']; exact iff_of_false (hlt _ hh u hu').not_gt (hmin u hu').not_gt
    · rw [e2 u hu', e2 v hv']; omega
  have H : IsGreatestNbr (OGraph.induce G (W ∪ R) r hr) W R h :=
    ⟨rfl, hlt, hh, fun w hw x hx hadj => by
      change r w ≤ r h
      rw [e1 w hw, e1 h hh]; exact hle w hw x hx hadj.1⟩
  refine ⟨r, hr, e1, hiff, hlt, isFlexible_of_greatest H ?_ ?_⟩
  · rw [sub_induce (W := W ∪ R) H.lower]
    exact (sameOrder_induce fun u hu v hv => by rw [e1 u hu, e1 v hv]).isFlexible_iff.1 h₁
  · rw [sub_induce (W := W ∪ R) H.upper]
    exact (sameOrder_induce fun u hu v hv => (hiff u hu v hv).symm).isFlexible_iff.1 h₂

/-! ### The arms of `Σ * Θ` -/

section Arms

variable {σ θ : Start V → List V} {q : Start V} {v : V}
  (H : IsGreatestNbr E W R h) (hσ : IsSystem (E.sub W H.lower) σ)
  (hθ : IsSystem (E.sub (insert h R) H.upper) θ) (hq : IsLinkStart E R h θ q)
  (S : CrossWords E W R h)

include H hσ hθ hq

/-- A start without a neighbour along `F` on its side keeps its member of `Λ`. -/
theorem greatestJoin_eq_joinTail {s : Start V} (hs : s.1 ∈ E.verts)
    (hF : ∀ u, (crossGraph E W R h).Adj s.1 u → ¬ SignOK E s u) :
    greatestJoin S q σ θ s = joinTail h R q σ θ s :=
  spanExtend_of_trivial S hs (spanWord_eq_singleton S hs hF)
    (joinTail_path H hσ hθ hq hs).1

/-- The arms at `w⁻`, `w ∈ W`, are those of `Σ`. -/
theorem greatestJoin_lower_neg (hv : v ∈ W) : greatestJoin S q σ θ (v, false) = σ (v, false) := by
  rw [greatestJoin_eq_joinTail H hσ hθ hq S (H.lower hv), joinTail_lower H hq hv (by simp)]
  intro u hu
  rcases hu.2 with h1 | h1
  · have := H.lt v hv u h1.2.2
    rw [signOK_false]; omega
  · exact absurd h1.2.2 (H.notMem hv)

/-- The arms at `w⁺`, where `w ∈ W \ {h}` has no neighbour in `R`, are those of `Σ`. -/
theorem greatestJoin_lower_pos (hv : v ∈ W) (hvh : v ≠ h) (hn : ∀ r ∈ R, ¬ E.graph.Adj v r) :
    greatestJoin S q σ θ (v, true) = σ (v, true) := by
  rw [greatestJoin_eq_joinTail H hσ hθ hq S (H.lower hv),
    joinTail_lower H hq hv fun e => hvh (congrArg Prod.fst e)]
  intro u hu
  rcases hu.2 with h1 | h1
  · exact absurd hu.1 (hn u h1.2.2)
  · exact absurd h1.2.2 (H.notMem hv)

/-- The arm at `h⁺` is that of `Θ`, continued by that of `Σ` if `h⁺` is the link start. -/
theorem greatestJoin_h_pos : greatestJoin S q σ θ (h, true) =
    if q = (h, true) then σ (h, true) else θ (h, true) := by
  rw [greatestJoin_eq_joinTail H hσ hθ hq S (H.lower H.mem)]
  · split_ifs with e
    · subst e
      rcases hq.cases H hθ with ⟨-, e⟩ | ⟨r, hr, e⟩
      · rw [joinTail_q, e]
        exact (hσ.arm (h, true) (by simpa using H.mem)).eq_cons.symm
      · cases (Prod.mk.inj e).2
    · exact joinTail_upper (fun h' => e h'.symm) (Or.inr rfl)
  · intro u hu
    rcases hu.2 with h1 | h1
    · exact absurd rfl h1.2.1
    · exact absurd h1.2.2 (H.notMem H.mem)

/-- The arms at `r⁺`, `r ∈ R`, are those of `Θ`. -/
theorem greatestJoin_upper_pos (hv : v ∈ R) : greatestJoin S q σ θ (v, true) = θ (v, true) := by
  rw [greatestJoin_eq_joinTail H hσ hθ hq S (H.right hv), joinTail_upper _ (Or.inl hv)]
  · rintro rfl
    rcases hq.cases H hθ with ⟨e, -⟩ | ⟨r, -, e⟩
    · obtain ⟨rfl, -⟩ := Prod.mk.inj e
      exact H.notMem H.mem hv
    · cases (Prod.mk.inj e).2
  · intro u hu
    rcases hu.2 with h1 | h1
    · exact absurd hv (H.notMem h1.1)
    · have := H.lt u h1.1 v hv
      rw [signOK_true]; omega

/-- The arm at `r⁻`, where `r ∈ R` has no neighbour in `W \ {h}`, is that of `Θ`, continued by the
arm of `Σ` at `h⁺` if it ends at `h`. -/
theorem greatestJoin_upper_neg (hv : v ∈ R) (hn : ∀ w ∈ W, w ≠ h → ¬ E.graph.Adj v w) :
    greatestJoin S q σ θ (v, false) =
      if q = (v, false) then θ (v, false) ++ (σ (h, true)).tail else θ (v, false) := by
  rw [greatestJoin_eq_joinTail H hσ hθ hq S (H.right hv)]
  · split_ifs with e
    · subst e; exact joinTail_q
    · exact joinTail_upper (fun h' => e h'.symm) (Or.inl hv)
  · intro u hu
    rcases hu.2 with h1 | h1
    · exact absurd hv (H.notMem h1.1)
    · exact absurd hu.1 (hn u h1.1 h1.2.1)

/-- An arm of `Σ * Θ` is trivial only if the `F`-word and the member of `Λ` are trivial. -/
theorem joinTail_of_greatestJoin_trivial {s : Start V} (hs : s.1 ∈ E.verts)
    (ht : greatestJoin S q σ θ s = [s.1]) : joinTail h R q σ θ s = [s.1] := by
  have e := spanExtend_apply S (joinTail h R q σ θ) ⟨s, hs⟩
  have hw : S.word s = [s.1] := by
    rcases (S.arm ⟨s, hs⟩).trivial_or with h1 | ⟨l, a, b, h1⟩
    · exact h1
    · have := congrArg List.length (e.symm.trans ht)
      simp [h1] at this
      omega
  rw [← ht, greatestJoin, spanExtend_of_trivial S hs hw (joinTail_path H hσ hθ hq hs).1]

/-- Nontrivial arms of `Σ` at the starts `w^±` other than `h⁺` stay nontrivial. -/
theorem greatestJoin_lower_ne {s : Start V} (hs : s.1 ∈ W) (hsh : s ≠ (h, true))
    (hne : σ s ≠ [s.1]) : greatestJoin S q σ θ s ≠ [s.1] := fun ht => hne (by
  rw [← joinTail_of_greatestJoin_trivial H hσ hθ hq S (H.lower hs) ht, joinTail_lower H hq hs hsh])

/-- Nontrivial arms of `Θ` stay nontrivial. -/
theorem greatestJoin_upper_ne {s : Start V} (hs : s.1 ∈ R ∨ s = (h, true))
    (hne : θ s ≠ [s.1]) : greatestJoin S q σ θ s ≠ [s.1] := fun ht => hne (by
  have hv : s.1 ∈ E.verts := by
    rcases hs with hs | rfl
    · exact H.right hs
    · exact H.lower H.mem
  have h1 := joinTail_of_greatestJoin_trivial H hσ hθ hq S hv ht
  by_cases e : s = q
  · subst e
    have harm := hθ.arm s (by simpa using hq.mem)
    rw [joinTail_q, harm.eq_cons] at h1
    simp only [List.cons_append, List.cons.injEq, List.append_eq_nil_iff, true_and] at h1
    rw [harm.eq_cons, h1.1]
  · rwa [joinTail_upper e hs] at h1)

end Arms

end Eppdc.Joining
