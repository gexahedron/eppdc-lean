module

public import Eppdc.Matchings.Exchange
public import Mathlib.Logic.Equiv.Sum
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Data.Fintype.EquivFin

/-!
# Assignment rows (Definition `joining:def-row`, Lemma `lem:rows`)

One or several rows are given by a type `X` of sources, a type `Y` of targets, the row indices
`rx : X → κ` and `ry : Y → κ`, and a classification `cl : Y ≃ Pt ⊕ (St × Bool)` of the targets:
`Pt` is the type of the targets that are ports, `St` the type of the stops, and `(s, false)`,
`(s, true)` are the two copies of the stop `s`.

* An assignment is a bijection `f : X ≃ Y` with `ry (f x) = rx x`.
* `rowMatching cl f`: the matching `A(f)` of the ports `X ⊕ Pt` of the rows.
* `rowLabel cl y`: the label of a target.
* `Exchangeable ℱ f x x'`, `exchangeGraph cl rx ℱ f`, `targetGraph ℱ f`, `rowGraph cl ry`.
* `flexible_rows`: Lemma `lem:rows` (i).
* `flexible_rows_of_rowwise`: a common form of (i) and (ii), without independence.
* `flexible_rows_independent`, `flexible_rows_sigma`, `flexible_rows_two`, `flexible_row_one`:
  Lemma `lem:rows` (ii) for rows given by `rx`, `ry`, for a family of rows, for two rows and for
  one row.
-/

@[expose] public section

namespace Eppdc

variable {X Y Pt St κ : Type*}

/-! ### The matching of an assignment -/

/-- The label of a target: the target itself if it is a port, the stop if it is a copy of a
stop. -/
def rowLabel (cl : Y ≃ Pt ⊕ (St × Bool)) (y : Y) : Pt ⊕ St := Sum.map id Prod.fst (cl y)

/-- The matching `A(f)` of the ports of the rows: a target `y` that is a port is paired with
the source assigned to it, and the two sources assigned the two copies of a stop are paired. -/
def rowMatching (cl : Y ≃ Pt ⊕ (St × Bool)) (f : X ≃ Y) : PerfMatching (X ⊕ Pt) where
  mate
    | Sum.inl x => Sum.elim Sum.inr
        (fun c => Sum.inl (f.symm (cl.symm (Sum.inr (c.1, !c.2))))) (cl (f x))
    | Sum.inr y => Sum.inl (f.symm (cl.symm (Sum.inl y)))
  mate_mate := by
    rintro (x | y)
    · rcases h : cl (f x) with y | ⟨s, b⟩
      · have hx : f.symm (cl.symm (Sum.inl y)) = x := by rw [← h]; simp
        simp [h, hx]
      · have hx : f.symm (cl.symm (Sum.inr (s, b))) = x := by rw [← h]; simp
        simp [h, hx]
    · simp
  mate_ne := by
    rintro (x | y)
    · rcases h : cl (f x) with y | ⟨s, b⟩
      · simp [h]
      · simp only [h, Sum.elim_inr, ne_eq, Sum.inl.injEq]
        intro h'
        rw [Equiv.symm_apply_eq, Equiv.symm_apply_eq, h] at h'
        simp at h'
    · simp

section rowMatching

variable (cl : Y ≃ Pt ⊕ (St × Bool)) (f : X ≃ Y)

@[simp] theorem rowMatching_mate_inr (y : Pt) :
    (rowMatching cl f).mate (Sum.inr y) = Sum.inl (f.symm (cl.symm (Sum.inl y))) := rfl

/-- The source assigned to a port `y` is paired with `y`. -/
theorem rowMatching_mate_of_port {x : X} {y : Pt} (h : cl (f x) = Sum.inl y) :
    (rowMatching cl f).mate (Sum.inl x) = Sum.inr y := by simp [rowMatching, h]

/-- The source assigned to a copy of a stop is paired with the source assigned to the other
copy. -/
theorem rowMatching_mate_of_stop {x : X} {s : St} {b : Bool} (h : cl (f x) = Sum.inr (s, b)) :
    (rowMatching cl f).mate (Sum.inl x) =
      Sum.inl (f.symm (cl.symm (Sum.inr (s, !b)))) := by simp [rowMatching, h]

/-- The label of the pair of a port of the rows in `A(f)`. -/
def portLabel : X ⊕ Pt → Pt ⊕ St := Sum.elim (fun x => rowLabel cl (f x)) Sum.inl

@[simp] theorem portLabel_inl (x : X) : portLabel cl f (Sum.inl x) = rowLabel cl (f x) := rfl

@[simp] theorem portLabel_inr (y : Pt) : portLabel cl f (Sum.inr y) = Sum.inl y := rfl

/-- The two ports of a pair of `A(f)` have the same label. -/
theorem portLabel_mate (z : X ⊕ Pt) :
    portLabel cl f ((rowMatching cl f).mate z) = portLabel cl f z := by
  rcases z with x | y
  · rcases h : cl (f x) with y | ⟨s, b⟩
    · rw [rowMatching_mate_of_port cl f h]; simp [rowLabel, h]
    · rw [rowMatching_mate_of_stop cl f h]; simp [rowLabel, h]
  · simp [rowLabel]

/-- Different pairs of `A(f)` have different labels. -/
theorem eq_or_eq_mate_of_portLabel_eq {z w : X ⊕ Pt}
    (h : portLabel cl f z = portLabel cl f w) : w = z ∨ w = (rowMatching cl f).mate z := by
  have key : ∀ (x : X) (l : Pt ⊕ (St × Bool)), cl (f x) = l → x = f.symm (cl.symm l) := by
    rintro x l rfl; simp
  rcases z with x | y
  · rcases hx : cl (f x) with y | ⟨s, b⟩
    · rw [rowMatching_mate_of_port cl f hx]
      rcases w with x' | y'
      · rcases hx' : cl (f x') with y' | ⟨s', b'⟩
        · left
          simp only [portLabel_inl, rowLabel, hx, hx', Sum.map_inl, id, Sum.inl.injEq] at h
          rw [key x' _ hx', key x _ hx, h]
        · simp [rowLabel, hx, hx'] at h
      · right
        simp only [portLabel_inl, portLabel_inr, rowLabel, hx, Sum.map_inl, id,
          Sum.inl.injEq] at h
        rw [h]
    · rw [rowMatching_mate_of_stop cl f hx]
      rcases w with x' | y'
      · rcases hx' : cl (f x') with y' | ⟨s', b'⟩
        · simp [rowLabel, hx, hx'] at h
        · simp only [portLabel_inl, rowLabel, hx, hx', Sum.map_inr, Sum.inr.injEq] at h
          subst h
          rw [key x' _ hx', key x _ hx]
          rcases b with _ | _ <;> rcases b' with _ | _ <;> simp
      · simp [rowLabel, hx] at h
  · rw [rowMatching_mate_inr]
    rcases w with x' | y'
    · rcases hx' : cl (f x') with y' | ⟨s', b'⟩
      · right
        simp only [portLabel_inl, portLabel_inr, rowLabel, hx', Sum.map_inl, id,
          Sum.inl.injEq] at h
        rw [key x' _ hx', h]
      · simp [rowLabel, hx'] at h
    · left
      simpa using h.symm

/-- A perfect matching of the ports of the rows whose pairs have equal labels is `A(f)`. -/
theorem rowMatching_eq {A : PerfMatching (X ⊕ Pt)}
    (h : ∀ z, portLabel cl f (A.mate z) = portLabel cl f z) : rowMatching cl f = A := by
  ext z : 1
  exact ((eq_or_eq_mate_of_portLabel_eq cl f (h z).symm).resolve_left (A.mate_ne z)).symm

/-- Interchanging the values of `f` at `x` and `x'` interchanges the ports `x` and `x'` in
`A(f)`. -/
theorem rowMatching_swap [DecidableEq X] [DecidableEq (X ⊕ Pt)] (x x' : X) :
    rowMatching cl ((Equiv.swap x x').trans f) =
      (rowMatching cl f).map (Equiv.swap (Sum.inl x) (Sum.inl x')) := by
  have hl : ∀ z, portLabel cl ((Equiv.swap x x').trans f) z =
      portLabel cl f (Equiv.swap (Sum.inl x) (Sum.inl x') z) := by
    rintro (u | y)
    · rw [Sum.inl_injective.swap_apply]; rfl
    · rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]; rfl
  refine rowMatching_eq cl _ fun z => ?_
  rw [hl, hl, PerfMatching.map_mate, Equiv.swap_apply_self, portLabel_mate, Equiv.symm_swap]

end rowMatching

/-! ### Exchanges -/

open Classical in
/-- The sources `x` and `x'` are exchangeable in `f`: the assignment that arises from `f` by
interchanging the values at `x` and `x'` belongs to `ℱ`.  (In `exchangeGraph` this is used for
two sources of the same row.) -/
def Exchangeable (ℱ : Set (X ≃ Y)) (f : X ≃ Y) (x x' : X) : Prop :=
  (Equiv.swap x x').trans f ∈ ℱ

theorem exchangeable_iff [h : DecidableEq X] {ℱ : Set (X ≃ Y)} {f : X ≃ Y} {x x' : X} :
    Exchangeable ℱ f x x' ↔ (Equiv.swap x x').trans f ∈ ℱ := by
  rw [Exchangeable]
  convert Iff.rfl

theorem Exchangeable.symm {ℱ : Set (X ≃ Y)} {f : X ≃ Y} {x x' : X}
    (h : Exchangeable ℱ f x x') : Exchangeable ℱ f x' x := by
  classical
  rw [exchangeable_iff] at h ⊢
  rwa [Equiv.swap_comm]

/-- The exchange graph of `f` on the set of all labels: two different labels are adjacent if
they are the labels of `f x` and `f x'` for two exchangeable sources `x`, `x'` of the same
row. -/
def exchangeGraph (cl : Y ≃ Pt ⊕ (St × Bool)) (rx : X → κ) (ℱ : Set (X ≃ Y)) (f : X ≃ Y) :
    SimpleGraph (Pt ⊕ St) where
  Adj l m := l ≠ m ∧ ∃ x x', rx x = rx x' ∧ Exchangeable ℱ f x x' ∧
    rowLabel cl (f x) = l ∧ rowLabel cl (f x') = m
  symm := ⟨fun _ _ ⟨h, x, x', h1, h2, h3, h4⟩ => ⟨h.symm, x', x, h1.symm, h2.symm, h4, h3⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The target graph at `f`: `f x` and `f x'` are adjacent for exchangeable sources `x ≠ x'`.
This is the target graph of the paper for one row; for several rows take the subgraph induced
on the targets of a row.  "Exchanges connect the row at `f`" means
`(targetGraph ℱ f).Preconnected`. -/
def targetGraph (ℱ : Set (X ≃ Y)) (f : X ≃ Y) : SimpleGraph Y where
  Adj y y' := y ≠ y' ∧ Exchangeable ℱ f (f.symm y) (f.symm y')
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem targetGraph_adj_apply {ℱ : Set (X ≃ Y)} {f : X ≃ Y} {x x' : X} :
    (targetGraph ℱ f).Adj (f x) (f x') ↔ x ≠ x' ∧ Exchangeable ℱ f x x' := by
  simp [targetGraph]

/-- If all bijections are allowed, then exchanges connect the row at every assignment. -/
theorem targetGraph_univ_preconnected (f : X ≃ Y) :
    (targetGraph (Set.univ : Set (X ≃ Y)) f).Preconnected := by
  intro y y'
  by_cases h : y = y'
  · rw [h]
  · exact SimpleGraph.Adj.reachable ⟨h, Set.mem_univ _⟩

/-- The graph on the rows: `i ≠ j` are adjacent if some stop has one copy in row `i` and one
copy in row `j`. -/
def rowGraph (cl : Y ≃ Pt ⊕ (St × Bool)) (ry : Y → κ) : SimpleGraph κ where
  Adj i j := i ≠ j ∧ ∃ s b, ry (cl.symm (Sum.inr (s, b))) = i ∧
    ry (cl.symm (Sum.inr (s, !b))) = j
  symm := ⟨fun _ _ ⟨h, s, b, h1, h2⟩ => ⟨h.symm, s, !b, h2, by simpa using h1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-! ### Flexible rows -/

/-- **Lemma `lem:rows` (i) (Flexible rows).**  Let `ℱ` be a nonempty set of allowed assignments
of one or several rows.  If the exchange graph of every `f ∈ ℱ` is connected, then the set of
the matchings `A(f)`, `f ∈ ℱ`, is flexible. -/
theorem flexible_rows [Finite X] [Finite Pt] (cl : Y ≃ Pt ⊕ (St × Bool)) (rx : X → κ)
    {ℱ : Set (X ≃ Y)} (hne : ℱ.Nonempty)
    (h : ∀ f ∈ ℱ, (exchangeGraph cl rx ℱ f).Preconnected) :
    Flexible (rowMatching cl '' ℱ) := by
  classical
  refine flexible_of_exchange_graph (V := Pt ⊕ St) (hne.image _) ?_
  rintro _ ⟨f, hf, rfl⟩
  refine ⟨portLabel cl f, exchangeGraph cl rx ℱ f, h f hf,
    fun z w => eq_or_eq_mate_of_portLabel_eq cl f, ?_⟩
  rintro l m ⟨hlm, x, x', -, hex, rfl, rfl⟩
  rw [exchangeable_iff] at hex
  set A := rowMatching cl f with hA
  have hxx' : x' ≠ x := fun h => hlm (h ▸ rfl)
  have hmate : (Sum.inl x' : X ⊕ Pt) ≠ A.mate (Sum.inl x) := fun h' => hlm <| by
    have := portLabel_mate cl f (Sum.inl x)
    rw [← hA, ← h'] at this
    exact this.symm
  refine ⟨Sum.inl x, Sum.inl x', rfl, rfl, fun h => hxx' (Sum.inl_injective h), hmate, _,
    Set.mem_image_of_mem _ hex, ?_, ?_⟩
  · intro h'
    rw [rowMatching_swap] at h'
    have h1 := congrArg (fun C => C.mate (Sum.inl x)) h'
    simp only [PerfMatching.map_mate, Equiv.symm_swap, Equiv.swap_apply_left] at h1
    rw [Equiv.swap_apply_of_ne_of_ne (fun h2 => hmate (A.mate_eq_iff.1 h2)) (A.mate_ne _),
      A.mate_inj] at h1
    exact hxx' (Sum.inl_injective h1)
  · intro z h1 h2 h3 h4
    rw [rowMatching_swap, PerfMatching.map_mate, Equiv.symm_swap,
      Equiv.swap_apply_of_ne_of_ne h1 h3,
      Equiv.swap_apply_of_ne_of_ne (fun h => h2 (A.mate_eq_iff.1 h))
        (fun h => h4 (A.mate_eq_iff.1 h))]

/-- **Lemma `lem:rows`, row by row.**  Let `ℱ` be a nonempty set of assignments of the rows
such that at every `f ∈ ℱ` the target graph induced on the targets of every row is connected,
and let the graph on the rows be connected.  Then the set of the matchings `A(f)` is
flexible.  (Independence of the choices in different rows is not needed.) -/
theorem flexible_rows_of_rowwise [Finite X] [Finite Pt] (cl : Y ≃ Pt ⊕ (St × Bool))
    (rx : X → κ) (ry : Y → κ) {ℱ : Set (X ≃ Y)} (hne : ℱ.Nonempty)
    (hrow : ∀ f ∈ ℱ, ∀ x, ry (f x) = rx x)
    (hconn : ∀ f ∈ ℱ, ∀ i, ((targetGraph ℱ f).induce {y | ry y = i}).Preconnected)
    (hrows : (rowGraph cl ry).Preconnected) :
    Flexible (rowMatching cl '' ℱ) := by
  refine flexible_rows cl rx hne fun f hf => ?_
  -- labels of targets in one row are connected
  have hsame : ∀ y y', ry y = ry y' →
      (exchangeGraph cl rx ℱ f).Reachable (rowLabel cl y) (rowLabel cl y') := by
    intro y y' hyy'
    obtain ⟨w⟩ := hconn f hf (ry y') ⟨y, hyy'⟩ ⟨y', rfl⟩
    have key : ∀ {u v : {y | ry y = ry y'}}, ((targetGraph ℱ f).induce _).Walk u v →
        (exchangeGraph cl rx ℱ f).Reachable (rowLabel cl u.1) (rowLabel cl v.1) := by
      intro u v p
      induction p with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons a b c e _ ih =>
        refine SimpleGraph.Reachable.trans ?_ ih
        by_cases hab : rowLabel cl a.1 = rowLabel cl b.1
        · rw [hab]
        · refine SimpleGraph.Adj.reachable ⟨hab, f.symm a.1, f.symm b.1, ?_, e.2, by simp,
            by simp⟩
          rw [← hrow f hf, ← hrow f hf, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          exact a.2.trans b.2.symm
    exact key w
  -- labels of targets in any two rows are connected
  have hall : ∀ {i j}, (rowGraph cl ry).Walk i j → ∀ y y', ry y = i → ry y' = j →
      (exchangeGraph cl rx ℱ f).Reachable (rowLabel cl y) (rowLabel cl y') := by
    intro i j p
    induction p with
    | nil => intro y y' h h'; exact hsame y y' (h.trans h'.symm)
    | cons e _ ih =>
      intro y y' h h'
      obtain ⟨-, s, b, h1, h2⟩ := e
      have e1 := hsame y (cl.symm (Sum.inr (s, b))) (h.trans h1.symm)
      have e2 := ih (cl.symm (Sum.inr (s, !b))) y' h2 h'
      have e3 : rowLabel cl (cl.symm (Sum.inr (s, b))) =
          rowLabel cl (cl.symm (Sum.inr (s, !b))) := by simp [rowLabel]
      exact e1.trans (e3 ▸ e2)
  -- every label occurs
  have hsurj : ∀ l : Pt ⊕ St, ∃ y, rowLabel cl y = l := by
    rintro (y | s)
    · exact ⟨cl.symm (Sum.inl y), by simp [rowLabel]⟩
    · exact ⟨cl.symm (Sum.inr (s, false)), by simp [rowLabel]⟩
  intro l m
  obtain ⟨y, rfl⟩ := hsurj l
  obtain ⟨y', rfl⟩ := hsurj m
  obtain ⟨w⟩ := hrows (ry y) (ry y')
  exact hall w y y' rfl rfl

/-! ### Independent choices in the rows -/

/-- The restriction of an assignment to the `i`-th row. -/
def rowPart {rx : X → κ} {ry : Y → κ} (f : X ≃ Y) (h : ∀ x, ry (f x) = rx x) (i : κ) :
    {x // rx x = i} ≃ {y // ry y = i} := f.subtypeEquiv fun x => by rw [h]

@[simp] theorem rowPart_apply_val {rx : X → κ} {ry : Y → κ} (f : X ≃ Y)
    (h : ∀ x, ry (f x) = rx x) (i : κ) (x : {x // rx x = i}) :
    (rowPart f h i x).1 = f x.1 := rfl

/-- The assignments whose restriction to the `i`-th row belongs to `ℱ i` for every `i`. -/
def independentRows (rx : X → κ) (ry : Y → κ)
    (ℱ : ∀ i, Set ({x // rx x = i} ≃ {y // ry y = i})) : Set (X ≃ Y) :=
  {f | ∃ h : ∀ x, ry (f x) = rx x, ∀ i, rowPart f h i ∈ ℱ i}

/-- **Lemma `lem:rows` (ii) (Flexible rows).**  Let the assignments of the rows be chosen
independently from nonempty sets `ℱ i`, let exchanges connect the `i`-th row at every member of
`ℱ i`, and let the graph on the rows (adjacent if they share a stop) be connected.  Then the
set of the matchings `A(f)` is flexible. -/
theorem flexible_rows_independent [Finite X] [Finite Pt] (cl : Y ≃ Pt ⊕ (St × Bool))
    (rx : X → κ) (ry : Y → κ) {ℱ : ∀ i, Set ({x // rx x = i} ≃ {y // ry y = i})}
    (hne : ∀ i, (ℱ i).Nonempty) (hconn : ∀ i, ∀ g ∈ ℱ i, (targetGraph (ℱ i) g).Preconnected)
    (hrows : (rowGraph cl ry).Preconnected) :
    Flexible (rowMatching cl '' independentRows rx ry ℱ) := by
  classical
  refine flexible_rows_of_rowwise cl rx ry ?_ (fun f hf => hf.1) ?_ hrows
  · choose g hg using hne
    let f : X ≃ Y := (Equiv.sigmaFiberEquiv rx).symm.trans
      ((Equiv.sigmaCongrRight g).trans (Equiv.sigmaFiberEquiv ry))
    have hf : ∀ x, f x = (g (rx x) ⟨x, rfl⟩).1 := fun _ => rfl
    have hf' : ∀ x, ry (f x) = rx x := fun x => (g (rx x) ⟨x, rfl⟩).2
    refine ⟨f, hf', fun i => ?_⟩
    have : rowPart f hf' i = g i := by
      ext ⟨x, rfl⟩
      exact hf x
    rw [this]
    exact hg i
  · rintro f ⟨hf, hfi⟩ i
    refine SimpleGraph.Preconnected.mono ?_ (hconn i _ (hfi i))
    rintro ⟨y, hy⟩ ⟨y', hy'⟩ ⟨hne', hex⟩
    refine ⟨fun h => hne' (Subtype.ext h), ?_⟩
    rw [exchangeable_iff] at hex ⊢
    have hx : rx (f.symm y) = i := by rw [← hf, f.apply_symm_apply]; exact hy
    have hx' : rx (f.symm y') = i := by rw [← hf, f.apply_symm_apply]; exact hy'
    have hrx : ∀ x, rx (Equiv.swap (f.symm y) (f.symm y') x) = rx x := by
      intro x
      by_cases h1 : x = f.symm y
      · rw [h1, Equiv.swap_apply_left, hx, hx']
      by_cases h2 : x = f.symm y'
      · rw [h2, Equiv.swap_apply_right, hx, hx']
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    refine ⟨fun x => (hf _).trans (hrx x), fun j => ?_⟩
    by_cases hj : j = i
    · subst hj
      convert hex using 1
      ext ⟨x, hxj⟩
      have := Subtype.val_injective.swap_apply (⟨f.symm y, hx⟩ : {x // rx x = j})
        ⟨f.symm y', hx'⟩ ⟨x, hxj⟩
      exact congrArg f this
    · convert hfi j using 1
      ext ⟨x, hxj⟩
      refine congrArg f (Equiv.swap_apply_of_ne_of_ne ?_ ?_)
      · rintro rfl; exact hj (hxj.symm.trans hx)
      · rintro rfl; exact hj (hxj.symm.trans hx')

/-- **Lemma `lem:rows` (ii), for a family of rows** with sources `Xr i` and targets `Yr i`. -/
theorem flexible_rows_sigma {Xr Yr : κ → Type*} [Finite (Σ i, Xr i)] [Finite Pt]
    (cl : (Σ i, Yr i) ≃ Pt ⊕ (St × Bool)) {ℱ : ∀ i, Set (Xr i ≃ Yr i)}
    (hne : ∀ i, (ℱ i).Nonempty) (hconn : ∀ i, ∀ g ∈ ℱ i, (targetGraph (ℱ i) g).Preconnected)
    (hrows : (rowGraph cl Sigma.fst).Preconnected) :
    Flexible {A | ∃ g : ∀ i, Xr i ≃ Yr i, (∀ i, g i ∈ ℱ i) ∧
      A = rowMatching cl (Equiv.sigmaCongrRight g)} := by
  classical
  have hset : {A | ∃ g : ∀ i, Xr i ≃ Yr i, (∀ i, g i ∈ ℱ i) ∧
      A = rowMatching cl (Equiv.sigmaCongrRight g)} =
      rowMatching cl '' (Equiv.sigmaCongrRight '' {g | ∀ i, g i ∈ ℱ i}) := by
    ext A
    constructor
    · rintro ⟨g, hg, rfl⟩; exact ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩; exact ⟨g, hg, rfl⟩
  rw [hset]
  refine flexible_rows_of_rowwise cl Sigma.fst Sigma.fst ?_ ?_ ?_ hrows
  · choose g hg using hne
    exact ⟨_, g, hg, rfl⟩
  · rintro _ ⟨g, -, rfl⟩ x; rfl
  · rintro _ ⟨g, hg, rfl⟩ i
    let φ : targetGraph (ℱ i) (g i) →g
        (targetGraph (Equiv.sigmaCongrRight '' {g | ∀ i, g i ∈ ℱ i})
          (Equiv.sigmaCongrRight g)).induce {y | y.1 = i} :=
      { toFun := fun y => ⟨⟨i, y⟩, rfl⟩
        map_rel' := by
          rintro y y' ⟨h, hex⟩
          rw [exchangeable_iff] at hex
          refine ⟨fun h' => h (eq_of_heq (Sigma.mk.inj h').2), ?_⟩
          rw [exchangeable_iff]
          refine ⟨Function.update g i ((Equiv.swap ((g i).symm y) ((g i).symm y')).trans (g i)),
            fun j => ?_, ?_⟩
          · by_cases hj : j = i
            · subst hj; simpa using hex
            · simpa [hj] using hg j
          · ext1 ⟨j, x⟩
            by_cases hj : j = i
            · subst hj
              have := (sigma_mk_injective (β := Xr) (i := j)).swap_apply
                ((g j).symm y) ((g j).symm y') x
              change _ = Equiv.sigmaCongrRight g (Equiv.swap ⟨j, _⟩ ⟨j, _⟩ ⟨j, x⟩)
              erw [this]
              simp
            · change _ = Equiv.sigmaCongrRight g (Equiv.swap ⟨i, _⟩ ⟨i, _⟩ ⟨j, x⟩)
              rw [Equiv.swap_apply_of_ne_of_ne (fun h => hj (congrArg Sigma.fst h))
                (fun h => hj (congrArg Sigma.fst h))]
              simp [hj] }
    refine (hconn i (g i) (hg i)).map φ ?_
    rintro ⟨⟨j, y⟩, rfl⟩
    exact ⟨y, rfl⟩

/-- **Lemma `lem:rows` (ii), for one row.**  If exchanges connect the row at every allowed
assignment, then the set of the matchings `A(f)` is flexible. -/
theorem flexible_row_one [Finite X] [Finite Pt] (cl : Y ≃ Pt ⊕ (St × Bool)) {ℱ : Set (X ≃ Y)}
    (hne : ℱ.Nonempty) (hconn : ∀ f ∈ ℱ, (targetGraph ℱ f).Preconnected) :
    Flexible (rowMatching cl '' ℱ) := by
  refine flexible_rows_of_rowwise cl (fun _ => ()) (fun _ => ()) hne (fun _ _ _ => rfl) ?_
    (fun _ _ => SimpleGraph.Reachable.refl _)
  intro f hf i
  let φ : targetGraph ℱ f →g (targetGraph ℱ f).induce {y | () = i} :=
    { toFun := fun y => ⟨y, rfl⟩, map_rel' := fun h => h }
  exact (hconn f hf).map φ fun y => ⟨y.1, rfl⟩

/-- **Lemma `lem:rows` (ii), for two rows** that share a stop. -/
theorem flexible_rows_two {X₁ X₂ Y₁ Y₂ : Type*} [Finite X₁] [Finite X₂] [Finite Pt]
    (cl : Y₁ ⊕ Y₂ ≃ Pt ⊕ (St × Bool)) {ℱ₁ : Set (X₁ ≃ Y₁)} {ℱ₂ : Set (X₂ ≃ Y₂)}
    (hne₁ : ℱ₁.Nonempty) (hne₂ : ℱ₂.Nonempty)
    (hconn₁ : ∀ f ∈ ℱ₁, (targetGraph ℱ₁ f).Preconnected)
    (hconn₂ : ∀ f ∈ ℱ₂, (targetGraph ℱ₂ f).Preconnected)
    (hstop : ∃ (s : St) (b : Bool) (y₁ : Y₁) (y₂ : Y₂),
      cl (Sum.inl y₁) = Sum.inr (s, b) ∧ cl (Sum.inr y₂) = Sum.inr (s, !b)) :
    Flexible (Set.image2 (fun f₁ f₂ => rowMatching cl (Equiv.sumCongr f₁ f₂)) ℱ₁ ℱ₂) := by
  classical
  have hset : Set.image2 (fun f₁ f₂ => rowMatching cl (Equiv.sumCongr f₁ f₂)) ℱ₁ ℱ₂ =
      rowMatching cl '' Set.image2 Equiv.sumCongr ℱ₁ ℱ₂ := by
    rw [Set.image_image2]
  rw [hset]
  refine flexible_rows_of_rowwise cl (Sum.elim (fun _ => false) fun _ => true)
    (Sum.elim (fun _ => false) fun _ => true) (hne₁.image2 hne₂) ?_ ?_ ?_
  · rintro _ ⟨f₁, -, f₂, -, rfl⟩ (x | x) <;> rfl
  · rintro _ ⟨f₁, hf₁, f₂, hf₂, rfl⟩ (_ | _)
    · let φ : targetGraph ℱ₁ f₁ →g (targetGraph (Set.image2 Equiv.sumCongr ℱ₁ ℱ₂)
          (Equiv.sumCongr f₁ f₂)).induce
            {y | Sum.elim (fun _ => false) (fun _ => true) y = false} :=
        { toFun := fun y => ⟨Sum.inl y, rfl⟩
          map_rel' := by
            rintro y y' ⟨h, hex⟩
            rw [exchangeable_iff] at hex
            refine ⟨fun h' => h (Sum.inl_injective h'), ?_⟩
            rw [exchangeable_iff]
            refine ⟨_, hex, f₂, hf₂, ?_⟩
            ext1 (x | x)
            · have := (Sum.inl_injective (α := X₁) (β := X₂)).swap_apply
                (f₁.symm y) (f₁.symm y') x
              exact (congrArg (Equiv.sumCongr f₁ f₂) this).symm
            · exact (congrArg (Equiv.sumCongr f₁ f₂)
                (Equiv.swap_apply_of_ne_of_ne
                  (a := (Sum.inl (f₁.symm y) : X₁ ⊕ X₂)) (b := Sum.inl (f₁.symm y'))
                  (x := Sum.inr x) Sum.inr_ne_inl Sum.inr_ne_inl)).symm }
      refine (hconn₁ f₁ hf₁).map φ ?_
      rintro ⟨y | y, hy⟩
      · exact ⟨y, rfl⟩
      · cases hy
    · let φ : targetGraph ℱ₂ f₂ →g (targetGraph (Set.image2 Equiv.sumCongr ℱ₁ ℱ₂)
          (Equiv.sumCongr f₁ f₂)).induce
            {y | Sum.elim (fun _ => false) (fun _ => true) y = true} :=
        { toFun := fun y => ⟨Sum.inr y, rfl⟩
          map_rel' := by
            rintro y y' ⟨h, hex⟩
            rw [exchangeable_iff] at hex
            refine ⟨fun h' => h (Sum.inr_injective h'), ?_⟩
            rw [exchangeable_iff]
            refine ⟨f₁, hf₁, _, hex, ?_⟩
            ext1 (x | x)
            · exact (congrArg (Equiv.sumCongr f₁ f₂)
                (Equiv.swap_apply_of_ne_of_ne
                  (a := (Sum.inr (f₂.symm y) : X₁ ⊕ X₂)) (b := Sum.inr (f₂.symm y'))
                  (x := Sum.inl x) Sum.inl_ne_inr Sum.inl_ne_inr)).symm
            · have := (Sum.inr_injective (α := X₁) (β := X₂)).swap_apply
                (f₂.symm y) (f₂.symm y') x
              exact (congrArg (Equiv.sumCongr f₁ f₂) this).symm }
      refine (hconn₂ f₂ hf₂).map φ ?_
      rintro ⟨y | y, hy⟩
      · cases hy
      · exact ⟨y, rfl⟩
  · obtain ⟨s, b, y₁, y₂, h₁, h₂⟩ := hstop
    have hadj : (rowGraph cl (Sum.elim (fun _ => false) fun _ => true)).Adj false true :=
      ⟨by simp, s, b, by rw [← h₁]; simp, by rw [← h₂]; simp⟩
    rintro (_ | _) (_ | _)
    · exact SimpleGraph.Reachable.refl _
    · exact hadj.reachable
    · exact hadj.symm.reachable
    · exact SimpleGraph.Reachable.refl _

end Eppdc
