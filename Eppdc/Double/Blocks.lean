module

public import Eppdc.Double.Cut

/-!
# Products of blocks and deletion of edges (`double:delete`, `double:link`)

The definitions follow Section `A2:s-blocks` of the paper.

* `IsBlock D T 𝔅 I τ`: the set `𝔅` of partial families on the set `T` of starts is a block with the
  inventory `I`, in which `τ v` words end at `v`.
* `ExchOn T β β' u w`: the partial family `β'` arises from `β` by an exchange between `u` and `w`.
* `Connects T 𝔅 U`: the block connects the set `U` of vertices.
* `prodBlocks T 𝔅`: the product of blocks.
* `isSystem_of_blocks`, `flexibleSet_of_blocks`: the principle `A2:blocks`.
* `flexibleSet_delete`: Lemma `double:delete`.
* `link_all`: Lemma `double:link`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Eppdc.Double

open Eppdc.Joining

universe u

variable {V : Type u} [DecidableEq V] {D D' : OGraph V} {T : Finset (Start V)}
  {𝔅 : Set (Start V → List V)} {ι κ : Type*} [Fintype ι]

/-- A block on the set `T` of starts (Definition `A2:block`): a nonempty set of partial families
with the inventory `I` in which `τ v` words end at `v`. -/
structure IsBlock (D : OGraph V) (T : Finset (Start V)) (𝔅 : Set (Start V → List V))
    (I : V → V → ℕ) (τ : V → ℕ) : Prop where
  nonempty : 𝔅.Nonempty
  head : ∀ β ∈ 𝔅, ∀ s ∈ T, (β s).head? = some s.1
  nodup : ∀ β ∈ 𝔅, ∀ s ∈ T, (β s).Nodup
  sign : ∀ β ∈ 𝔅, ∀ s ∈ T, ∀ u ∈ (β s).tail, SignOK D s u
  inv : ∀ β ∈ 𝔅, ∀ u v, ∑ s ∈ T, ec (β s) u v = I u v
  tgt : ∀ β ∈ 𝔅, ∀ v, ∑ s ∈ T, lc (β s) v = τ v

/-- The partial family `β'` on `T` arises from `β` by an exchange between `u` and `w`. -/
def ExchOn (T : Finset (Start V)) (β β' : Start V → List V) (u w : V) : Prop :=
  u ≠ w ∧ ∃ a ∈ T, ∃ b ∈ T, (β a).getLast? = some u ∧ (β b).getLast? = some w ∧
    (β' a).getLast? = some w ∧ (β' b).getLast? = some u ∧
    ∀ c ∈ T, c ≠ a → c ≠ b → (β' c).getLast? = (β c).getLast?

/-- The block connects the set `U` of vertices (Definition `A2:block`). -/
def Connects (T : Finset (Start V)) (𝔅 : Set (Start V → List V)) (U : Set V) : Prop :=
  ∀ β ∈ 𝔅, ∀ u ∈ U, ∀ w ∈ U,
    Relation.ReflTransGen (fun a b => ∃ β' ∈ 𝔅, ExchOn T β β' a b) u w

/-- The product of blocks. -/
def prodBlocks (T : ι → Finset (Start V)) (𝔅 : ι → Set (Start V → List V)) :
    Set (Start V → List V) :=
  {σ | ∀ i, ∃ β ∈ 𝔅 i, ∀ s ∈ T i, σ s = β s}

variable {T : ι → Finset (Start V)} {𝔅 𝔅' : ι → Set (Start V → List V)}
  {I I' : ι → V → V → ℕ} {τ : ι → V → ℕ}

theorem sum_starts_blocks (hdisj : Pairwise fun i j => Disjoint (T i) (T j))
    (hcov : ∀ s, s ∈ D.starts ↔ ∃ i, s ∈ T i) (f : Start V → ℕ) :
    ∑ s ∈ D.starts, f s = ∑ i, ∑ s ∈ T i, f s := by
  have : D.starts = Finset.univ.biUnion T := by
    ext s; rw [hcov]; simp
  rw [this, Finset.sum_biUnion]
  exact fun i _ j _ hij => hdisj hij

theorem inv_prod (hB : ∀ i, IsBlock D (T i) (𝔅 i) (I i) (τ i))
    (hdisj : Pairwise fun i j => Disjoint (T i) (T j)) (hcov : ∀ s, s ∈ D.starts ↔ ∃ i, s ∈ T i)
    {σ : Start V → List V} (hσ : σ ∈ prodBlocks T 𝔅) (u v : V) :
    ∑ s ∈ D.starts, ec (σ s) u v = ∑ i, I i u v := by
  rw [sum_starts_blocks hdisj hcov]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨β, hβ, h⟩ := hσ i
  rw [← (hB i).inv β hβ]
  exact Finset.sum_congr rfl fun s hs => by rw [h s hs]

/-- **The first part of `A2:blocks`**: every member of the product is a system if the inventories
add up to twice the sum of all edges and two words end at every vertex. -/
theorem isSystem_of_blocks (hB : ∀ i, IsBlock D (T i) (𝔅 i) (I i) (τ i))
    (hdisj : Pairwise fun i j => Disjoint (T i) (T j)) (hcov : ∀ s, s ∈ D.starts ↔ ∃ i, s ∈ T i)
    (h2 : ∀ u v, D.graph.Adj u v → ∑ i, I i u v = 2)
    (h0 : ∀ u v, ¬ D.graph.Adj u v → ∑ i, I i u v = 0)
    (hτ : ∀ v ∈ D.verts, ∑ i, τ i v = 2) :
    ∀ σ ∈ prodBlocks T 𝔅, IsSystem D σ := by
  intro σ hσ
  have hinv := inv_prod hB hdisj hcov hσ
  refine isSystem_of_relaxed (isRelaxedSystem_of_sums (fun s hs _ => ?_)
    (fun s hs h => absurd h (Set.notMem_empty s)) (fun u v h => ?_) fun v hv => ?_)
  · obtain ⟨i, hi⟩ := (hcov s).1 hs
    obtain ⟨β, hβ, h⟩ := hσ i
    refine ⟨?_, isChain_of_ec fun u v h => ?_, ?_, ?_⟩
    · rw [h s hi]; exact (hB i).head β hβ s hi
    · by_contra hn
      have h3 := hinv u v
      rw [h0 u v hn] at h3
      have := (Finset.sum_eq_zero_iff.1 h3) s hs
      omega
    · rw [h s hi]; exact (hB i).nodup β hβ s hi
    · rw [h s hi]; exact (hB i).sign β hβ s hi
  · rw [hinv, h2 u v h]
  · rw [sum_starts_blocks hdisj hcov, ← hτ v hv]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨β, hβ, h⟩ := hσ i
    rw [← (hB i).tgt β hβ]
    exact Finset.sum_congr rfl fun s hs => by rw [h s hs]

theorem prodBlocks_nonempty (hne : ∀ i, (𝔅 i).Nonempty)
    (hdisj : Pairwise fun i j => Disjoint (T i) (T j)) : (prodBlocks T 𝔅).Nonempty := by
  classical
  choose β hβ using hne
  refine ⟨fun s => if h : ∃ i, s ∈ T i then β h.choose s else [], fun i => ⟨β i, hβ i, ?_⟩⟩
  intro s hs
  have h : ∃ i, s ∈ T i := ⟨i, hs⟩
  have : h.choose = i := by
    by_contra hne
    exact Finset.disjoint_left.1 (hdisj hne) h.choose_spec hs
  simp only [h, dite_true, this]

/-- A set of systems is flexible if the exchanges at every member connect all vertices
(Corollary `cor:exchange`). -/
theorem flexibleSet_of_exchange {𝔖 : Set (Start V → List V)} (hne : 𝔖.Nonempty)
    (hsys : ∀ σ ∈ 𝔖, IsSystem D σ)
    (hc : ∀ σ ∈ 𝔖, ∀ u ∈ D.verts, ∀ w ∈ D.verts,
      Relation.ReflTransGen (fun a b => ∃ σ' ∈ 𝔖, ExchOn D.starts σ σ' a b) u w) :
    FlexibleSet D 𝔖 := by
  refine ⟨hsys, fun M => ?_⟩
  have hp : ∀ t ∈ (fun σ (s : D.Port) => (σ s.1).getLast?) '' 𝔖, Paired t := by
    rintro _ ⟨σ, hσ, rfl⟩
    exact paired_of_isSystem (hsys σ hσ)
  suffices hx : _ by
    obtain ⟨_, ⟨σ, hσ, rfl⟩, h⟩ := exists_famCloses_of_exchange (hne.image _) hp hx M
    exact ⟨σ, hσ, h⟩
  · rintro _ ⟨σ, hσ, rfl⟩ x y
    obtain ⟨u, hu, hu'⟩ := (hsys σ hσ).exists_last x
    obtain ⟨w, hw, hw'⟩ := (hsys σ hσ).exists_last y
    dsimp only
    rw [hu', hw']
    refine Relation.ReflTransGen.lift some ?_ _ _ (hc σ hσ u hu w hw)
    rintro a b ⟨σ', hσ', hab, p, hp, q, hq, h1, h2, h3, h4, h5⟩
    refine ⟨_, ⟨σ', hσ', rfl⟩, fun e => hab (Option.some.inj e), ⟨p, OGraph.mem_starts.1 hp⟩,
      ⟨q, OGraph.mem_starts.1 hq⟩, h1, h2, h3, h4, fun c hc hc' => ?_⟩
    exact h5 c.1 (OGraph.mem_starts.2 c.2) (fun e => hc (Subtype.ext e))
      fun e => hc' (Subtype.ext e)

/-- An exchange within a factor is an exchange within the product. -/
theorem exch_prod (hdisj : Pairwise fun i j => Disjoint (T i) (T j))
    (hcov : ∀ s, s ∈ D.starts ↔ ∃ i, s ∈ T i) {σ : Start V → List V}
    (hσ : σ ∈ prodBlocks T 𝔅) {i : ι} {β β' : Start V → List V} (hβ : ∀ s ∈ T i, σ s = β s)
    (hβ' : β' ∈ 𝔅 i) {u w : V} (h : ExchOn (T i) β β' u w) :
    ∃ σ' ∈ prodBlocks T 𝔅, ExchOn D.starts σ σ' u w := by
  classical
  obtain ⟨huw, a, ha, b, hb, h1, h2, h3, h4, h5⟩ := h
  have hmem : ∀ {s}, s ∈ T i → s ∈ D.starts := fun h => (hcov _).2 ⟨i, h⟩
  refine ⟨fun s => if s ∈ T i then β' s else σ s, fun j => ?_, huw, a, hmem ha, b, hmem hb,
    ?_, ?_, ?_, ?_, fun c _ hca hcb => ?_⟩
  · by_cases hj : j = i
    · subst hj
      exact ⟨β', hβ', fun s hs => ite_eq_left hs⟩
    · obtain ⟨γ, hγ, h⟩ := hσ j
      refine ⟨γ, hγ, fun s hs => ?_⟩
      exact (ite_eq_right (Finset.disjoint_left.1 (hdisj hj) hs)).trans (h s hs)
  · rw [hβ a ha, h1]
  · rw [hβ b hb, h2]
  · simp only [ha, ite_true, h3]
  · simp only [hb, ite_true, h4]
  · by_cases hc : c ∈ T i
    · simp only [hc, ite_true]
      rw [h5 c hc hca hcb, hβ c hc]
    · simp only [hc, ite_false]

/-- **The second part of `A2:blocks`**: if the sets connected by the blocks link all vertices, then
the product of the blocks is flexible. -/
theorem flexibleSet_of_blocks (hB : ∀ i, IsBlock D (T i) (𝔅 i) (I i) (τ i))
    (hdisj : Pairwise fun i j => Disjoint (T i) (T j)) (hcov : ∀ s, s ∈ D.starts ↔ ∃ i, s ∈ T i)
    (h2 : ∀ u v, D.graph.Adj u v → ∑ i, I i u v = 2)
    (h0 : ∀ u v, ¬ D.graph.Adj u v → ∑ i, I i u v = 0)
    (hτ : ∀ v ∈ D.verts, ∑ i, τ i v = 2)
    (𝒰 : κ → Set V) (hU : ∀ k, ∃ i, Connects (T i) (𝔅 i) (𝒰 k))
    (hlink : ∀ u ∈ D.verts, ∀ w ∈ D.verts,
      Relation.ReflTransGen (fun a b => ∃ k, a ∈ 𝒰 k ∧ b ∈ 𝒰 k) u w) :
    FlexibleSet D (prodBlocks T 𝔅) := by
  refine flexibleSet_of_exchange (prodBlocks_nonempty (fun i => (hB i).nonempty) hdisj)
    (isSystem_of_blocks hB hdisj hcov h2 h0 hτ) fun σ hσ u hu w hw => ?_
  have hstep : ∀ a b, (∃ k, a ∈ 𝒰 k ∧ b ∈ 𝒰 k) → Relation.ReflTransGen
      (fun a b => ∃ σ' ∈ prodBlocks T 𝔅, ExchOn D.starts σ σ' a b) a b := by
    rintro a b ⟨k, ha, hb⟩
    obtain ⟨i, hi⟩ := hU k
    obtain ⟨β, hβ, h⟩ := hσ i
    refine Relation.ReflTransGen.mono (fun x y => ?_) a b (hi β hβ a ha b hb)
    rintro ⟨β', hβ', h'⟩
    exact exch_prod hdisj hcov hσ h hβ' h'
  have := hlink u hu w hw
  clear hw
  induction this with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ h ih => exact ih.trans (hstep _ _ h)

/-- **Lemma `double:delete` (Deleting edges).**  Let all members of the product of the blocks `𝔅ᵢ` be
systems on `D`, let `D'` arise from `D` by deleting edges, and let `𝔅ᵢ'` be a block on the same set of
starts in which the same number of words end at every vertex.  If the inventories of the blocks
`𝔅ᵢ'` add up to those of the blocks `𝔅ᵢ` minus twice the sum of the deleted edges, and the sets
connected by the blocks `𝔅ᵢ'` link all vertices, then the product of the blocks `𝔅ᵢ'` is a flexible
set of systems on `D'`. -/
theorem flexibleSet_delete (hB : ∀ i, IsBlock D (T i) (𝔅 i) (I i) (τ i))
    (hdisj : Pairwise fun i j => Disjoint (T i) (T j)) (hcov : ∀ s, s ∈ D.starts ↔ ∃ i, s ∈ T i)
    (hsys : ∀ σ ∈ prodBlocks T 𝔅, IsSystem D σ)
    (hverts : D'.verts = D.verts) (hrank : D'.rank = D.rank) (hle : D'.graph ≤ D.graph)
    (hB' : ∀ i, IsBlock D (T i) (𝔅' i) (I' i) (τ i))
    (hkeep : ∀ u v, D'.graph.Adj u v → ∑ i, I' i u v = ∑ i, I i u v)
    (hdel : ∀ u v, D.graph.Adj u v → ¬ D'.graph.Adj u v → ∑ i, I' i u v + 2 = ∑ i, I i u v)
    (hother : ∀ u v, ¬ D.graph.Adj u v → ∑ i, I' i u v = ∑ i, I i u v)
    (𝒰 : κ → Set V) (hU : ∀ k, ∃ i, Connects (T i) (𝔅' i) (𝒰 k))
    (hlink : ∀ u ∈ D.verts, ∀ w ∈ D.verts,
      Relation.ReflTransGen (fun a b => ∃ k, a ∈ 𝒰 k ∧ b ∈ 𝒰 k) u w) :
    FlexibleSet D' (prodBlocks T 𝔅') := by
  classical
  obtain ⟨σ, hσ⟩ := prodBlocks_nonempty (fun i => (hB i).nonempty) hdisj
  have hs := hsys σ hσ
  have hstarts : D'.starts = D.starts := by rw [OGraph.starts, OGraph.starts, hverts]
  have hinv : ∀ u v, ∑ i, I i u v = if D.graph.Adj u v then 2 else 0 := fun u v => by
    rw [← inv_prod hB hdisj hcov hσ,
      relaxed_edge_sum_ite (Pair.isRelaxedSystem_of_isSystem hs ∅)]
  refine flexibleSet_of_blocks (I := I') (τ := τ) (fun i => ?_) hdisj
    (fun s => by rw [hstarts, hcov]) (fun u v h => ?_) (fun u v h => ?_) (fun v hv => ?_) 𝒰 hU
    (by rwa [hverts])
  · refine ⟨(hB' i).nonempty, (hB' i).head, (hB' i).nodup, fun β hβ s hs u hu => ?_, (hB' i).inv,
      (hB' i).tgt⟩
    have := (hB' i).sign β hβ s hs u hu
    unfold SignOK at this ⊢
    rwa [hrank]
  · rw [hkeep u v h, hinv, ite_eq_left (hle h)]
  · by_cases h' : D.graph.Adj u v
    · have := hdel u v h' h
      rw [hinv, ite_eq_left h'] at this
      omega
    · rw [hother u v h', hinv, ite_eq_right h']
  · rw [hverts] at hv
    rw [← system_term_sum hs hv, sum_starts_blocks hdisj hcov]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨β, hβ, h⟩ := hσ i
    rw [← (hB i).tgt β hβ]
    exact Finset.sum_congr rfl fun s hs => by rw [h s hs]

/-- **Lemma `double:link`.**  Let `ℓ ∈ {5, 6}` and `m ≥ ℓ + 5`.  A symmetric relation that contains all
pairs from `{0, …, ℓ-2, ℓ}`, all pairs `{k-1, k+1}` with `ℓ ≤ k ≤ m-5` and all pairs from
`{m-5, …, m}` connects all of `0, …, m`. -/
theorem link_all {ℓ m : ℕ} (_hℓ : ℓ = 5 ∨ ℓ = 6) (hm : ℓ + 5 ≤ m) {r : ℕ → ℕ → Prop}
    (hr : ∀ a b, r a b → r b a)
    (h1 : ∀ a b, (a + 2 ≤ ℓ ∨ a = ℓ) → (b + 2 ≤ ℓ ∨ b = ℓ) → r a b)
    (h2 : ∀ k, ℓ ≤ k → k + 5 ≤ m → r (k - 1) (k + 1))
    (h3 : ∀ a b, m ≤ a + 5 → a ≤ m → m ≤ b + 5 → b ≤ m → r a b) :
    ∀ a ≤ m, ∀ b ≤ m, Relation.ReflTransGen r a b := by
  have hs : ∀ a b, Relation.ReflTransGen r a b → Relation.ReflTransGen r b a := by
    intro a b h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ h ih => exact (Relation.ReflTransGen.single (hr _ _ h)).trans ih
  -- all vertices from `ℓ - 1` on are connected with `m`
  have key : ∀ n a, m - a ≤ n → ℓ ≤ a + 1 → a ≤ m → Relation.ReflTransGen r a m := by
    intro n
    induction n with
    | zero =>
      intro a h _ h'
      obtain rfl : a = m := by omega
      exact Relation.ReflTransGen.refl
    | succ n ih =>
      intro a h h' h''
      by_cases h4 : m ≤ a + 5
      · exact Relation.ReflTransGen.single (h3 a m h4 h'' (by omega) le_rfl)
      · have h5 := h2 (a + 1) (by omega) (by omega)
        rw [Nat.add_sub_cancel] at h5
        exact (Relation.ReflTransGen.single h5).trans (ih (a + 1 + 1) (by omega) (by omega)
          (by omega))
  have key' : ∀ a ≤ m, Relation.ReflTransGen r a m := by
    intro a ha
    by_cases h : ℓ ≤ a + 1
    · exact key _ a le_rfl h ha
    · exact (Relation.ReflTransGen.single (h1 a ℓ (by omega) (Or.inr rfl))).trans
        (key _ ℓ le_rfl (by omega) (by omega))
  exact fun a ha b hb => (key' a ha).trans (hs _ _ (key' b hb))

end Eppdc.Double
