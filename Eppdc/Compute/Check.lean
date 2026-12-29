module

public import Eppdc.Compute.Sound
public import Eppdc.Compute.Transport
public import Mathlib.Data.List.Nodup

/-!
# Checks and what they prove

For the ordered graph `natGraph n c` (see `Eppdc.Compute.Checker` for the encodings) and a list `L`
of certificates `(A, W)`:

* `checkFlexible k c L`: all `W` are systems, and every perfect matching of the starts is closed by
  one of them; here `n = k + 3`.  `checkFlexible_sound` gives `FlexibleSet`.
* `checkRelaxed k c free L`: the same for relaxed systems.
* `checkUpTo k c p q L`: the same for the perfect matchings without the pair of the starts with
  the numbers `p` and `q`; here `n = k + 4`.
* `finOGraph G`: the graph `G` on `Fin n` in its natural order, with the versions
  `checkFlexible_fin`, `checkRelaxed_fin`, `checkUpTo_fin` of the three theorems.
* `matchings`, `exists_mem_matchings`: an explicit list of all perfect matchings of a list of
  ports, with the proof of its completeness.
-/

@[expose] public section

namespace Eppdc.Compute

open Eppdc

/-! ### The checks -/

/-- All members of the list are relaxed systems. -/
def checkSystems (n c : ℕ) (free : List ℕ) (L : List (ℕ × ℕ)) : Bool := L.all (sysB n c free)

/-- The systems of the list form a flexible set, `n = k + 3`. -/
def checkFlexible (k c : ℕ) (L : List (ℕ × ℕ)) : Bool :=
  cond (checkSystems (Nat.add k 3) c [] L) (flexAllB k (L.map Prod.fst)) false

/-- The relaxed systems of the list form a flexible set, `n = k + 3`. -/
def checkRelaxed (k c : ℕ) (free : List ℕ) (L : List (ℕ × ℕ)) : Bool :=
  cond (checkSystems (Nat.add k 3) c free L) (flexAllB k (L.map Prod.fst)) false

/-- The systems of the list form a set that is flexible up to the pair of the starts with the
numbers `p` and `q`, `n = k + 4`. -/
def checkUpTo (k c p q : ℕ) (L : List (ℕ × ℕ)) : Bool :=
  cond (checkSystems (Nat.add k 4) c [] L)
    (flexUpB k (Nat.mul 8 p) (Nat.mul 8 q)
      ((portsFrom (Nat.mul 2 (Nat.add k 4)) 0).filter fun x => not (Nat.beq x (Nat.mul 8 p)))
      (L.map Prod.fst)) false

/-- The set of the systems encoded in a list of certificates. -/
def sysSet (n : ℕ) (L : List (ℕ × ℕ)) : Set (Start ℕ → List ℕ) := {σ | ∃ x ∈ L, σ = sysOf n x.2}

theorem checkSystems_sound {n c : ℕ} {free : List ℕ} {L : List (ℕ × ℕ)}
    (h : checkSystems n c free L = true) :
    ∀ x ∈ L, IsRelaxedSystem (natGraph n c) {s | startNum s ∈ free} (sysOf n x.2) ∧
      Encodes n x.1 (sysOf n x.2) := fun x hx =>
  sysB_sound (List.all_eq_true.1 h x hx)

theorem ClosesOn.mono {f m : ℕ → ℕ} {S S' : List ℕ} (h : ClosesOn f m S) (hS : ∀ x ∈ S', x ∈ S) :
    ClosesOn f m S' := fun x hx y hy => h x (hS x hx) y (hS y hy)

theorem GoodOn.of_mem_iff {f : ℕ → ℕ} {S S' : List ℕ} (h : GoodOn f S) (hS : ∀ x, x ∈ S' ↔ x ∈ S) :
    GoodOn f S' := fun p hp =>
  let ⟨h1, h2⟩ := h p ((hS p).1 hp); ⟨(hS _).2 h1, h2⟩

theorem flexAllB_sound {k c : ℕ} (hk : k ≤ 13) {L : List (ℕ × ℕ)}
    (hL : ∀ x ∈ L, Encodes (k + 3) x.1 (sysOf (k + 3) x.2))
    (h : flexAllB k (L.map Prod.fst) = true) (M : PerfMatching (natGraph (k + 3) c).Port) :
    ∃ x ∈ L, SysCloses (natGraph (k + 3) c) (sysOf (k + 3) x.2) M := by
  have hports : portsFrom (2 * (k + 3)) 0 = 0 :: portsFrom (2 * k + 5) 1 := by
    rw [show 2 * (k + 3) = 2 * k + 5 + 1 by omega]; rfl
  obtain ⟨A, hA, hc⟩ := flexB_sound k 0 (portsFrom (2 * k + 5) 1) (L.map Prod.fst)
    portsFrom_length (hports ▸ portsFrom_nodup)
    (hports ▸ fun p hp => isPort_of_mem (by omega) hp)
    (fun A hA => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hA
      exact hports ▸ (hL x hx).1) h (matchFun M) (hports ▸ goodOn_matchFun M)
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hA
  exact ⟨x, hx, sysCloses_of_closesOn (hL x hx) M (hports ▸ hc)⟩

/-- **Soundness of `checkRelaxed`.** -/
theorem checkRelaxed_sound {k c : ℕ} (hk : k ≤ 13) {free : List ℕ} {L : List (ℕ × ℕ)}
    (h : checkRelaxed k c free L = true) :
    RelaxedFlexibleSet (natGraph (k + 3) c) {s | startNum s ∈ free} (sysSet (k + 3) L) := by
  unfold checkRelaxed at h
  rw [cond_false_eq_true] at h
  have hs := checkSystems_sound h.1
  refine ⟨?_, fun M => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (hs x hx).1
  · obtain ⟨x, hx, hc⟩ := flexAllB_sound hk (fun x hx => (hs x hx).2) h.2 M
    exact ⟨_, ⟨x, hx, rfl⟩, hc⟩

theorem isSystem_of_nil {n c : ℕ} {σ : Start ℕ → List ℕ}
    (h : IsRelaxedSystem (natGraph n c) {s | startNum s ∈ ([] : List ℕ)} σ) :
    IsSystem (natGraph n c) σ :=
  ⟨fun s hs => h.arm s hs (by simp), h.edge_twice, h.term_twice⟩

/-- **Soundness of `checkFlexible`.** -/
theorem checkFlexible_sound {k c : ℕ} (hk : k ≤ 13) {L : List (ℕ × ℕ)}
    (h : checkFlexible k c L = true) :
    FlexibleSet (natGraph (k + 3) c) (sysSet (k + 3) L) := by
  have := checkRelaxed_sound (free := []) hk h
  exact ⟨fun σ hσ => isSystem_of_nil (this.1 σ hσ), this.2⟩

/-- **Soundness of `checkUpTo`.** -/
theorem checkUpTo_sound {k c : ℕ} (hk : k ≤ 12) {L : List (ℕ × ℕ)}
    (p q : (natGraph (k + 4) c).Port)
    (h : checkUpTo k c (startNum p.1) (startNum q.1) L = true) :
    FlexibleUpTo (natGraph (k + 4) c) p q := by
  unfold checkUpTo at h
  rw [cond_false_eq_true] at h
  have hs := checkSystems_sound h.1
  intro M hM
  set P := portsFrom (2 * (k + 4)) 0 with hP
  set T := P.filter fun x => not (Nat.beq x (Nat.mul 8 (startNum p.1))) with hT
  have hpP : portOf p.1 ∈ P := mem_ports.2 ⟨p.1, Finset.mem_range.1 p.2, rfl⟩
  have hTm : ∀ x, x ∈ T ↔ x ∈ P ∧ x ≠ portOf p.1 := by
    intro x
    rw [hT, List.mem_filter]
    refine and_congr Iff.rfl ?_
    rw [Bool.not_eq_true']
    refine ⟨fun h e => ?_, fun h => natBeq_false h⟩
    rw [show x = Nat.mul 8 (startNum p.1) from e, Nat.beq_refl] at h
    exact absurd h (by simp)
  have hmem : ∀ x, x ∈ portOf p.1 :: T ↔ x ∈ P := by
    intro x
    rw [List.mem_cons, hTm]
    constructor
    · rintro (rfl | h)
      · exact hpP
      · exact h.1
    · intro h
      by_cases hx : x = portOf p.1
      · exact .inl hx
      · exact .inr ⟨h, hx⟩
  have hnd : (portOf p.1 :: T).Nodup :=
    List.nodup_cons.2 ⟨fun h => ((hTm _).1 h).2 rfl, List.Nodup.filter _ portsFrom_nodup⟩
  have hlen : T.length = 2 * (k + 1) + 5 := by
    have := ((List.perm_ext_iff_of_nodup hnd portsFrom_nodup).2 hmem).length_eq
    rw [List.length_cons, portsFrom_length] at this
    omega
  obtain ⟨A, hA, hc⟩ := flexUpB_sound k (portOf p.1) (portOf q.1) T (L.map Prod.fst) hlen hnd
    (fun x hx => isPort_of_mem (by omega) ((hmem x).1 hx))
    (fun A hA => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hA
      exact (hs x hx).2.1.of_mem_iff hmem) h.2 (matchFun M)
    ((goodOn_matchFun M).of_mem_iff hmem)
    (by
      rw [matchFun_portOf]
      exact fun e => hM (Subtype.ext (portOf_injective e)))
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hA
  exact ⟨_, isSystem_of_nil (hs x hx).1,
    sysCloses_of_closesOn (hs x hx).2 M (hc.mono fun y hy => (hmem y).2 hy)⟩

/-! ### Graphs on `Fin n` -/

/-- The graph `G` on `Fin n` in the natural order. -/
def finOGraph {n : ℕ} (G : SimpleGraph (Fin n)) : OGraph (Fin n) :=
  OGraph.ofGraph G (fun i => (i.1 : ℤ)) fun _ _ h => Fin.ext (Int.ofNat_inj.1 h)

/-- The bit mask `c` describes the graph `G`. -/
def IsMask {n : ℕ} (G : SimpleGraph (Fin n)) (c : ℕ) : Prop :=
  ∀ i j : Fin n, i ≠ j → (G.Adj i j ↔ c.testBit (edgeIdx i j) = true)

/-- The graph on `Fin n` with the bit mask `c` in the natural order is isomorphic to
`natGraph n c`. -/
def natFinIso {n : ℕ} [NeZero n] {G : SimpleGraph (Fin n)} {c : ℕ} (h : IsMask G c) :
    OGraph.Iso (natGraph n c) (finOGraph G) where
  fwd := Fin.ofNat n
  inv := fun i => i.1
  to_mem := fun _ _ => Finset.mem_univ _
  inv_mem := fun i _ => Finset.mem_range.2 i.2
  inv_to := fun _ hv => Nat.mod_eq_of_lt (Finset.mem_range.1 hv)
  to_inv := fun i _ => Fin.ext (Nat.mod_eq_of_lt i.2)
  adj_to := fun u v huv => by
    obtain ⟨hu, hv, hne, hb⟩ := huv
    have e1 : (Fin.ofNat n u).1 = u := Nat.mod_eq_of_lt hu
    have e2 : (Fin.ofNat n v).1 = v := Nat.mod_eq_of_lt hv
    exact (h _ _ fun e => hne (by rw [← e1, e, e2])).2 (by rw [e1, e2]; exact hb)
  adj_inv := fun i j hij => by
    have hij : G.Adj i j := hij
    exact ⟨i.2, j.2, fun e => hij.ne (Fin.ext e), (h i j hij.ne).1 hij⟩
  lt_iff := fun u hu v hv => by
    change (u : ℤ) < (v : ℤ) ↔ ((u % n : ℕ) : ℤ) < ((v % n : ℕ) : ℤ)
    rw [Nat.mod_eq_of_lt (Finset.mem_range.1 hu), Nat.mod_eq_of_lt (Finset.mem_range.1 hv)]

/-- The system on `Fin n` encoded by the number `W`. -/
def finSys (n : ℕ) [NeZero n] (W : ℕ) (s : Start (Fin n)) : List (Fin n) :=
  (sysOf n W (s.1.1, s.2)).map (Fin.ofNat n)

/-- The set of the systems on `Fin n` encoded in a list of certificates. -/
def finSysSet (n : ℕ) [NeZero n] (L : List (ℕ × ℕ)) : Set (Start (Fin n) → List (Fin n)) :=
  {σ | ∃ x ∈ L, σ = finSys n x.2}

theorem image_push_sysSet {n : ℕ} [NeZero n] {G : SimpleGraph (Fin n)} {c : ℕ} (h : IsMask G c)
    (L : List (ℕ × ℕ)) : (natFinIso h).push '' sysSet n L = finSysSet n L := by
  ext σ
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩

/-- `checkFlexible` for a graph on `Fin (k + 3)` in the natural order. -/
theorem checkFlexible_fin {k c : ℕ} (hk : k ≤ 13) {G : SimpleGraph (Fin (k + 3))} (hG : IsMask G c)
    {L : List (ℕ × ℕ)} (h : checkFlexible k c L = true) :
    FlexibleSet (finOGraph G) (finSysSet (k + 3) L) := by
  rw [← image_push_sysSet hG]
  exact (natFinIso hG).flexibleSet_push (checkFlexible_sound hk h)

/-- `checkRelaxed` for a graph on `Fin (k + 3)` in the natural order. -/
theorem checkRelaxed_fin {k c : ℕ} (hk : k ≤ 13) {G : SimpleGraph (Fin (k + 3))} (hG : IsMask G c)
    {free : List ℕ} {L : List (ℕ × ℕ)} (h : checkRelaxed k c free L = true) :
    RelaxedFlexibleSet (finOGraph G) {s | startNum (s.1.1, s.2) ∈ free} (finSysSet (k + 3) L) := by
  rw [← image_push_sysSet hG]
  exact (natFinIso hG).relaxedFlexibleSet_push (checkRelaxed_sound hk h)

/-- A start of a graph on `Fin n` as a port. -/
def finPort {n : ℕ} (G : SimpleGraph (Fin n)) (s : Start (Fin n)) : (finOGraph G).Port :=
  ⟨s, Finset.mem_univ _⟩

/-- `checkUpTo` for a graph on `Fin (k + 4)` in the natural order. -/
theorem checkUpTo_fin {k c : ℕ} (hk : k ≤ 12) {G : SimpleGraph (Fin (k + 4))} (hG : IsMask G c)
    (p q : Start (Fin (k + 4))) {L : List (ℕ × ℕ)}
    (h : checkUpTo k c (startNum (p.1.1, p.2)) (startNum (q.1.1, q.2)) L = true) :
    FlexibleUpTo (finOGraph G) (finPort G p) (finPort G q) := by
  have := (natFinIso hG).flexibleUpTo_mp (checkUpTo_sound hk
    ((natFinIso hG).port.symm (finPort G p)) ((natFinIso hG).port.symm (finPort G q)) h)
  rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this

/-- An ordered graph `D` whose vertices in increasing order are `f 0, f 1, …` is isomorphic to
the corresponding graph on `Fin n`.  With `Iso.flexibleUpTo_mp` and similar theorems this transfers
the statements about explicit small graphs to arbitrary vertex types. -/
noncomputable def finIso {V : Type*} {n : ℕ} [Nonempty (Fin n)] (G : SimpleGraph (Fin n))
    (D : OGraph V) (f : Fin n ↪ V) (hf : Finset.univ.map f = D.verts)
    (hadj : ∀ i j, G.Adj i j ↔ D.graph.Adj (f i) (f j))
    (hlt : ∀ i j, i < j → D.rank (f i) < D.rank (f j)) : OGraph.Iso (finOGraph G) D where
  fwd := f
  inv := Function.invFun f
  to_mem := fun i _ => mem_of_map_univ hf i
  inv_mem := fun _ _ => Finset.mem_univ _
  inv_to := fun i _ => Function.leftInverse_invFun f.injective i
  to_inv := fun v hv => by
    obtain ⟨i, rfl⟩ := exists_of_map_univ hf hv
    rw [Function.leftInverse_invFun f.injective i]
  adj_to := fun i j h => (hadj i j).1 h
  adj_inv := fun u v h => by
    obtain ⟨i, rfl⟩ := exists_of_map_univ hf (D.adj_mem h).1
    obtain ⟨j, rfl⟩ := exists_of_map_univ hf (D.adj_mem h).2
    rw [Function.leftInverse_invFun f.injective i, Function.leftInverse_invFun f.injective j]
    exact (hadj i j).2 h
  lt_iff := fun i _ j _ => by
    change (i.1 : ℤ) < (j.1 : ℤ) ↔ _
    rw [Int.ofNat_lt]
    constructor
    · exact fun h => hlt i j h
    · intro h
      by_contra h'
      rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt h') with h2 | h2
      · exact absurd (hlt j i h2) (by omega)
      · rw [Fin.ext h2] at h; exact absurd h (lt_irrefl _)

/-! ### Enumeration of all perfect matchings -/

/-- All ways to choose an element `v` of a list, with the list of the others. -/
def splits : List ℕ → List (ℕ × List ℕ)
  | [] => []
  | v :: l => (v, l) :: (splits l).map fun x => (x.1, v :: x.2)

/-- All perfect matchings of `2 k` ports, as lists of pairs. -/
def matchings : ℕ → List ℕ → List (List (ℕ × ℕ))
  | 0, _ => [[]]
  | k + 1, S => match S with
    | [] => []
    | u :: S => (splits S).flatMap fun x => (matchings k x.2).map fun P => (u, x.1) :: P

theorem exists_mem_splits {S : List ℕ} {v : ℕ} (hv : v ∈ S) :
    ∃ l, (v, l) ∈ splits S ∧ (v :: l).Perm S := by
  induction S with
  | nil => simp at hv
  | cons w S ih =>
    rcases List.mem_cons.1 hv with rfl | hv
    · exact ⟨S, by simp [splits], .refl _⟩
    · obtain ⟨l, h1, h2⟩ := ih hv
      exact ⟨w :: l, List.mem_cons_of_mem _ (List.mem_map.2 ⟨_, h1, rfl⟩),
        (List.Perm.swap w v l).trans (h2.cons w)⟩

/-- **Completeness of the enumeration**: every perfect matching `m` of the ports `S` occurs in the
list, as a list of pairs `(p, m p)` that contains every port once. -/
theorem exists_mem_matchings (k : ℕ) : ∀ {S : List ℕ} {m : ℕ → ℕ}, S.length = 2 * k → S.Nodup →
    GoodOn m S → ∃ P ∈ matchings k S, (∀ x ∈ P, m x.1 = x.2) ∧
      (P.flatMap fun x => [x.1, x.2]).Perm S := by
  induction k with
  | zero =>
    intro S m hlen _ _
    exact ⟨[], by simp [matchings], by simp, by simp [List.length_eq_zero_iff.1 hlen]⟩
  | succ k ih =>
    intro S m hlen hnd hm
    cases S with
    | nil => simp at hlen
    | cons u S =>
      obtain ⟨l, h1, h2⟩ := exists_mem_splits (mate_mem_tail hm)
      have h3 : (u :: m u :: l).Perm (u :: S) := h2.cons u
      have hnd' := h3.nodup_iff.2 hnd
      have hm' : GoodOn m l := by
        refine hm.erase (u := u) (by simp) fun x => ?_
        rw [← h3.mem_iff]
        simp only [List.nodup_cons, List.mem_cons, not_or] at hnd' ⊢
        constructor
        · intro hx
          exact ⟨.inr (.inr hx), fun e => hnd'.1.2 (e ▸ hx), fun e => hnd'.2.1 (e ▸ hx)⟩
        · rintro ⟨h | h | h, h4, h5⟩
          · exact absurd h h4
          · exact absurd h h5
          · exact h
      have hl := h3.length_eq
      simp only [List.length_cons] at hl hlen
      obtain ⟨P, hP, h4, h5⟩ := ih (by omega) hnd'.of_cons.of_cons hm'
      refine ⟨(u, m u) :: P, List.mem_flatMap.2 ⟨_, h1, List.mem_map.2 ⟨P, hP, rfl⟩⟩, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · rfl
        · exact h4 x hx
      · exact ((h5.cons (m u)).cons u).trans h3

/-- Every exterior matching of `natGraph n c` occurs in the enumeration. -/
theorem exists_mem_matchings_port {n c : ℕ} (M : PerfMatching (natGraph n c).Port) :
    ∃ P ∈ matchings n (portsFrom (2 * n) 0), ∀ s : (natGraph n c).Port,
      (portOf s.1, portOf (M.mate s).1) ∈ P ∨ (portOf (M.mate s).1, portOf s.1) ∈ P := by
  obtain ⟨P, hP, h1, h2⟩ := exists_mem_matchings n portsFrom_length portsFrom_nodup
    (goodOn_matchFun M)
  refine ⟨P, hP, fun s => ?_⟩
  have hs := h2.mem_iff.2 (mem_ports.2 ⟨s.1, Finset.mem_range.1 s.2, rfl⟩)
  obtain ⟨⟨a, b⟩, hx, h3⟩ := List.mem_flatMap.1 hs
  have h4 := h1 _ hx
  have h5 := goodOn_matchFun M _ (mem_ports.2 ⟨s.1, Finset.mem_range.1 s.2, rfl⟩)
  rw [← matchFun_portOf]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
  dsimp only at h4
  rcases h3 with h3 | h3
  · rw [h3, h4]; exact .inl hx
  · refine .inr ?_
    have h6 := goodOn_matchFun M a (h2.mem_iff.1 (List.mem_flatMap.2 ⟨_, hx, by simp⟩))
    rw [h3, ← h4, h6.2.1, h4]; exact hx

end Eppdc.Compute
