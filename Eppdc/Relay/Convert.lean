module

public import Eppdc.Relay.Defs
public import Eppdc.SmallStatements

/-!
# Two-fold families and systems of ordered graphs

The passage between the families of `Eppdc/Relay/Defs.lean` and the systems and strong double systems of
the ordered graph on `v + Q` with smallest vertex `v`.
-/

@[expose] public section

namespace Eppdc.Relay

open Eppdc SimpleGraph PerfMatching Joining Branch

universe u

variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {g : V → ℤ} {v : V} {Q W : Finset V}
  {σ : Start V → List V} {mark : (Start V → List V) → Prop}

omit [DecidableEq V] in
theorem isChain_induce {hg : Set.InjOn g W} {w : List V} (h : w.IsChain G.Adj)
    (hw : ∀ u ∈ w, u ∈ W) : w.IsChain (OGraph.induce G W g hg).graph.Adj := by
  induction w with
  | nil => exact List.isChain_nil
  | cons a l ih =>
    cases l with
    | nil => exact List.isChain_singleton _
    | cons b l =>
      obtain ⟨h1, h2⟩ := List.isChain_cons_cons.1 h
      exact List.isChain_cons_cons.2 ⟨⟨h1, hw a (by simp), hw b (by simp)⟩,
        ih h2 fun u hu => hw u (List.mem_cons_of_mem _ hu)⟩

/-- Counting starts by sums. -/
theorem sum_ec_eq {S : Finset (Start V)} (h : ∀ s ∈ S, (σ s).Nodup) (a b : V) :
    ∑ s ∈ S, ec (σ s) a b = (S.filter fun s => UsesEdge (σ s) a b).card := by
  rw [Finset.card_filter]
  exact Finset.sum_congr rfl fun s hs => ec_eq (h s hs)

theorem sum_lc_eq {S : Finset (Start V)} (y : V) :
    ∑ s ∈ S, lc (σ s) y = (S.filter fun s => (σ s).getLast? = some y).card := by
  rw [Finset.card_filter]; rfl

open Classical in
/-- The edges and the terminal vertices of a system, as sums. -/
theorem sums_of_isRelaxedSystem {hg : Set.InjOn g W} {free : Set (Start V)}
    (h : IsRelaxedSystem (OGraph.induce G W g hg) free σ) :
    (∀ s ∈ st W, IsPathFrom (OGraph.induce G W g hg) s.1 (σ s)) ∧
    (∀ a b, ∑ s ∈ st W, ec (σ s) a b = if G.Adj a b ∧ a ∈ W ∧ b ∈ W then 2 else 0) ∧
    ∀ y, ∑ s ∈ st W, lc (σ s) y = if y ∈ W then 2 else 0 := by
  have h1 : ∀ s ∈ st W, IsPathFrom (OGraph.induce G W g hg) s.1 (σ s) := fun s hs => by
    by_cases hf : s ∈ free
    · exact h.path s hs hf
    · exact isPathFrom_of_isArm (h.arm s hs hf)
  refine ⟨h1, fun a b => ?_, fun y => ?_⟩
  · rw [sum_ec_eq fun s hs => (h1 s hs).2.2]
    split_ifs with hab
    · exact h.edge_twice a b hab
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro s hs hu
      exact hab (hu.rel (h1 s hs).2.1)
  · rw [sum_lc_eq]
    split_ifs with hy
    · exact h.term_twice y hy
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro s hs hu
      exact hy ((h1 s hs).mem_verts (mem_st.1 hs) y (List.mem_of_getLast? hu))

theorem isTwo_of_isRelaxedSystem {hg : Set.InjOn g (insert v Q : Finset V)}
    (hmin : ∀ u ∈ Q, g v < g u)
    (h : IsRelaxedSystem (OGraph.induce G (insert v Q) g hg) {(v, false)} σ) : IsTwo G g v Q σ := by
  obtain ⟨h1, h2, h3⟩ := sums_of_isRelaxedSystem h
  have hv : v ∉ Q := fun hv => lt_irrefl _ (hmin v hv)
  have hs : ∀ u b, u ∈ insert v Q → ((u, b) : Start V) ∈ st (insert v Q) := fun u b hu =>
    mem_st.2 hu
  refine ⟨fun u hu => ?_, fun u hu => ?_, fun b => ?_, h2, h3⟩
  · have hu' : u ∈ insert v Q := Finset.mem_insert_of_mem hu
    have h4 := arm_of_isArm hu' (h.arm (u, true) (hs u _ hu') (by simp))
    refine h4.imp fun y hy => ?_
    have h5 : g u < g y := signOK_true.1 hy.2
    refine ⟨(Finset.mem_insert.1 hy.1).resolve_left ?_, h5⟩
    rintro rfl
    exact absurd (hmin u hu) (not_lt.2 h5.le)
  · have hu' : u ∈ insert v Q := Finset.mem_insert_of_mem hu
    have h4 := arm_of_isArm hu' (h.arm (u, false) (hs u _ hu') (by
      rw [Set.mem_singleton_iff]
      exact startNe (memNe hu hv) _ _))
    refine h4.imp fun y hy => ?_
    exact (Finset.mem_insert.1 hy.1).imp id fun h => ⟨h, signOK_false.1 hy.2⟩
  · refine (arm_of_isPathFrom (Finset.mem_insert_self _ _) (h1 (v, b)
      (hs v b (Finset.mem_insert_self _ _)))).imp fun y hy => ?_
    exact (Finset.mem_insert.1 hy.1).resolve_left hy.2

theorem isRelaxedSystem_of_isTwo {hg : Set.InjOn g (insert v Q : Finset V)}
    (hmin : ∀ u ∈ Q, g v < g u) (h : IsTwo G g v Q σ) :
    IsRelaxedSystem (OGraph.induce G (insert v Q) g hg) {(v, false)} σ := by
  have hv : v ∉ Q := fun hv => lt_irrefl _ (hmin v hv)
  have harm : ∀ {P : V → Prop} {s : Start V} {w : List V}, s.1 ∈ insert v Q → Arm G P s.1 w →
      (∀ y, P y → y ∈ insert v Q ∧ SignOK (OGraph.induce G (insert v Q) g hg) s y) →
      IsArm (OGraph.induce G (insert v Q) g hg) s w := fun hs h hP =>
    ⟨h.1, isChain_induce h.2.1 fun u hu => (h.mem hu).elim (fun e => e ▸ hs) fun h => (hP u h).1,
      h.2.2.1, fun u hu => (hP u (h.2.2.2 u hu)).2⟩
  have hnd : ∀ s ∈ st (insert v Q), (σ s).Nodup := by
    rintro ⟨u, b⟩ hu
    rcases Finset.mem_insert.1 (mem_st.1 hu) with rfl | hu
    · exact (h.dep b).2.2.1
    · cases b
      · exact (h.neg u hu).2.2.1
      · exact (h.pos u hu).2.2.1
  refine ⟨?_, ?_, fun a b hab => ?_, fun y hy => ?_⟩
  · rintro ⟨u, b⟩ hu₀ hf
    have hu' : u ∈ insert v Q := mem_st.1 hu₀
    clear hu₀
    rcases Finset.mem_insert.1 hu' with rfl | hu
    · obtain rfl : b = true := by
        cases b
        · exact absurd rfl hf
        · rfl
      exact harm (s := (u, true)) hu' (h.dep true) fun y hy =>
        ⟨Finset.mem_insert_of_mem hy, signOK_true.2 (hmin y hy)⟩
    · cases b
      · refine harm (s := (u, false)) hu' (h.neg u hu) fun y hy => ?_
        rcases hy with rfl | hy
        · exact ⟨Finset.mem_insert_self _ _, signOK_false.2 (hmin u hu)⟩
        · exact ⟨Finset.mem_insert_of_mem hy.1, signOK_false.2 hy.2⟩
      · exact harm (s := (u, true)) hu' (h.pos u hu) fun y hy =>
          ⟨Finset.mem_insert_of_mem hy.1, signOK_true.2 hy.2⟩
  · rintro s - hf
    obtain rfl : s = (v, false) := hf
    have h1 := h.dep false
    exact ⟨h1.1, isChain_induce h1.2.1 fun u hu => Finset.mem_insert.2 (h1.mem hu), h1.2.2.1⟩
  · have := h.edge a b
    rw [sum_ec_eq hnd, ite_eq_left (show G.Adj a b ∧ _ from hab)] at this
    exact this
  · have := h.term y
    rw [sum_lc_eq, ite_eq_left (show y ∈ insert v Q from hy)] at this
    exact this

/-- The two descriptions of the ports of an ordered graph on `W`. -/
def portSt {hg : Set.InjOn g W} : (OGraph.induce G W g hg).Port ≃ (st W : Finset (Start V)) :=
  Equiv.subtypeEquivRight fun _ => mem_st.symm

omit [DecidableEq V] in
theorem clo_portSt {hg : Set.InjOn g W} {M : PerfMatching (OGraph.induce G W g hg).Port} :
    Clo (st W) σ (M.map portSt) ↔ SysCloses (OGraph.induce G W g hg) σ M :=
  famCloses_map portSt (fun _ => rfl) M

omit [DecidableEq V] in
theorem clo_iff_sysCloses {hg : Set.InjOn g W} {M : PerfMatching (st W : Finset (Start V))} :
    Clo (st W) σ M ↔ SysCloses (OGraph.induce G W g hg) σ (M.map portSt.symm) := by
  rw [← clo_portSt, map_map_symm]

/-- A strong double system gives a flexible set of two-fold families. -/
theorem twoFlex_of_strongDouble {hg : Set.InjOn g (insert v Q : Finset V)} (hv : v ∉ Q)
    {𝔖 : Set (Start V → List V)} (h : StrongDouble (OGraph.induce G (insert v Q) g hg) v 𝔖)
    (hm : ∀ σ ∈ 𝔖, mark σ) : TwoFlex G g v Q fun σ => Nontriv v σ ∧ mark σ := by
  have hmin : ∀ u ∈ Q, g v < g u := fun u hu =>
    lt_of_le_of_ne (h.2.1 u (Finset.mem_insert_of_mem hu)) fun e =>
      hv (hg (by simp) (by simp [hu]) e ▸ hu)
  intro M
  obtain ⟨σ, hσ, hc⟩ := h.2.2.1.2 (M.map (portSt (G := G) (g := g) (hg := hg)).symm)
  have h1 := isTwo_of_isRelaxedSystem hmin (h.2.2.1.1 σ hσ)
  refine ⟨σ, h1, ⟨fun b => (h1.dep b).last_ne ?_, hm σ hσ⟩, clo_iff_sysCloses.2 hc⟩
  cases b
  · exact (h.2.2.2 σ hσ).2
  · exact (h.2.2.2 σ hσ).1

/-- A strongly double order in the sense of `Dbl` has a strong double system. -/
theorem strongDouble_of_twoFlex {hg : Set.InjOn g (insert v Q : Finset V)}
    (hmin : ∀ u ∈ Q, g v < g u) (h : TwoFlex G g v Q fun σ => Nontriv v σ ∧ mark σ) :
    ∃ 𝔖, StrongDouble (OGraph.induce G (insert v Q) g hg) v 𝔖 ∧ ∀ σ ∈ 𝔖, mark σ := by
  refine ⟨{σ | IsTwo G g v Q σ ∧ Nontriv v σ ∧ mark σ}, ⟨Finset.mem_insert_self _ _, fun u hu => ?_,
    ⟨fun σ h => isRelaxedSystem_of_isTwo hmin h.1, fun M => ?_⟩, fun σ h =>
      ⟨(h.1.dep true).two_le (h.2.1 true), (h.1.dep false).two_le (h.2.1 false)⟩⟩, fun σ h => h.2.2⟩
  · rcases Finset.mem_insert.1 hu with rfl | hu
    · exact le_rfl
    · exact (hmin u hu).le
  · obtain ⟨σ, h1, h2, h3⟩ := h (M.map portSt)
    exact ⟨σ, ⟨h1, h2⟩, clo_portSt.1 h3⟩

theorem Dbl.exists_strongDouble {hg : Set.InjOn g (insert v Q : Finset V)}
    (hmin : ∀ u ∈ Q, g v < g u) (h : Dbl G g v Q) :
    ∃ 𝔖, StrongDouble (OGraph.induce G (insert v Q) g hg) v 𝔖 :=
  let ⟨𝔖, h, _⟩ := strongDouble_of_twoFlex (mark := fun _ => True) hmin (h.mono fun _ h => ⟨h, trivial⟩)
  ⟨𝔖, h⟩

/-- A system on `v, Q` is a two-fold family; the arm at `v⁻` is trivial. -/
theorem isTwo_of_isSystem {hg : Set.InjOn g (insert v Q : Finset V)}
    (hmin : ∀ u ∈ Q, g v < g u) (h : IsSystem (OGraph.induce G (insert v Q) g hg) σ) :
    IsTwo G g v Q σ :=
  isTwo_of_isRelaxedSystem hmin ⟨fun s hs _ => h.arm s hs, fun s hs _ => isPathFrom_of_isArm (h.arm s hs),
    h.edge_twice, h.term_twice⟩

/-- Exchanging the names of the two paths at `v`. -/
theorem IsTwo.swap (hv : v ∉ Q) (h : IsTwo G g v Q σ) :
    IsTwo G g v Q (σ ∘ Equiv.swap (v, true) (v, false)) := by
  let e : Equiv.Perm (Start V) := Equiv.swap (v, true) (v, false)
  have h1 : ∀ u ∈ Q, ∀ b, e (u, b) = (u, b) := fun u hu b =>
    Equiv.swap_apply_of_ne_of_ne (startNe (memNe hu hv) _ _) (startNe (memNe hu hv) _ _)
  have h2 : ∀ b, e (v, b) = (v, !b) := fun b => by
    cases b
    · exact Equiv.swap_apply_right _ _
    · exact Equiv.swap_apply_left _ _
  have h3 : ∀ s, s ∈ st (insert v Q) ↔ e s ∈ st (insert v Q) := by
    rintro ⟨u, b⟩
    by_cases hu : u = v
    · subst hu; rw [h2]; simp
    · by_cases hu' : u ∈ Q
      · rw [h1 u hu']
      · rw [show e (u, b) = (u, b) from Equiv.swap_apply_of_ne_of_ne
          (fun e => hu (congrArg Prod.fst e)) fun e => hu (congrArg Prod.fst e)]
  refine ⟨fun u hu => ?_, fun u hu => ?_, fun b => ?_, fun a b => ?_, fun y => ?_⟩
  · change Arm G _ u (σ (e (u, true)))
    rw [h1 u hu]; exact h.pos u hu
  · change Arm G _ u (σ (e (u, false)))
    rw [h1 u hu]; exact h.neg u hu
  · change Arm G _ v (σ (e (v, b)))
    rw [h2]; exact h.dep _
  · rw [← h.edge a b]
    exact Finset.sum_equiv e h3 fun _ _ => rfl
  · rw [← h.term y]
    exact Finset.sum_equiv e h3 fun _ _ => rfl

end Eppdc.Relay
