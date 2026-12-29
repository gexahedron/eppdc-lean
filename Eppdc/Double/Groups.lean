module

public import Eppdc.Double.Check

/-!
# Heads, centres and the complete groups (`double:groups`)

* `IsHead s k h`: the word `h` is a head at the start `s` with centre `k`.
* `centreFam`: the block of the two arms with centre `k`; `isBlock_centre`, `connects_centre`.
* `oldPre`, `newPre`: the prefixes of Table `double:t-groups`.
* `IsHead.replace`, `group_inventory`: Lemma `double:groups`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Eppdc.Double

open Eppdc.Joining

/-- The word `h` is a head at the start `s` with centre `k`: it begins with the origin of `s`, ends
with `k`, has distinct letters, does not contain `k - 1` and `k + 1`, and `k - 1`, `k + 1` and all
its letters after the first one lie on the side that is prescribed by `s`. -/
structure IsHead (s : Start ℕ) (k : ℕ) (h : List ℕ) : Prop where
  head : h.head? = some s.1
  last : h.getLast? = some k
  nodup : h.Nodup
  pred : k - 1 ∉ h
  succ : k + 1 ∉ h
  sides : ∀ u, u ∈ h.tail ∨ u = k - 1 ∨ u = k + 1 → if s.2 then s.1 < u else u < s.1

/-- The block of the two arms with centre `k`: the heads at the two starts in `T` are completed by
the tails `(k, k - 1, k + 1)` and `(k, k + 1, k - 1)` in one of the two assignments. -/
def centreFam (head : Start ℕ → List ℕ) (T : Finset (Start ℕ)) (k : ℕ) :
    Set (Start ℕ → List ℕ) :=
  {β | ∃ s₀ ∈ T, ∀ s ∈ T, β s = head s ++ if s = s₀ then [k - 1, k + 1] else [k + 1, k - 1]}

/-- The contribution of the two tails with centre `k` to the inventory. -/
def tailInv (k u v : ℕ) : ℕ := ec [k, k - 1, k + 1] u v + ec [k, k + 1, k - 1] u v

variable {D : OGraph ℕ} {head : Start ℕ → List ℕ} {s s' : Start ℕ} {k : ℕ}

theorem isBlock_centre (hr : ∀ u, D.rank u = (u : ℤ)) (hk : 1 ≤ k) (hs : s ≠ s')
    (h : IsHead s k (head s)) (h' : IsHead s' k (head s')) :
    IsBlock D {s, s'} (centreFam head {s, s'} k)
      (fun u v => ∑ t ∈ ({s, s'} : Finset (Start ℕ)), ec (head t) u v + tailInv k u v)
      fun v => (if v = k - 1 then 1 else 0) + if v = k + 1 then 1 else 0 := by
  have hmem : ∀ t ∈ ({s, s'} : Finset (Start ℕ)), IsHead t k (head t) := by
    intro t ht
    rcases Finset.mem_insert.1 ht with rfl | ht
    · exact h
    · obtain rfl := Finset.mem_singleton.1 ht; exact h'
  have hform : ∀ β ∈ centreFam head {s, s'} k, ∀ t ∈ ({s, s'} : Finset (Start ℕ)),
      β t = head t ++ [k - 1, k + 1] ∨ β t = head t ++ [k + 1, k - 1] := by
    rintro β ⟨s₀, -, hβ⟩ t ht
    rw [hβ t ht]
    by_cases e : t = s₀
    · exact Or.inl (by rw [ite_eq_left e])
    · exact Or.inr (by rw [ite_eq_right e])
  have htwo : ∀ β ∈ centreFam head {s, s'} k,
      (β s = head s ++ [k - 1, k + 1] ∧ β s' = head s' ++ [k + 1, k - 1]) ∨
      (β s = head s ++ [k + 1, k - 1] ∧ β s' = head s' ++ [k - 1, k + 1]) := by
    rintro β ⟨s₀, hs₀, hβ⟩
    have h1 := hβ s (by simp)
    have h2 := hβ s' (by simp)
    rcases Finset.mem_insert.1 hs₀ with rfl | hs₀
    · rw [ite_eq_left rfl] at h1
      rw [ite_eq_right hs.symm] at h2
      exact Or.inl ⟨h1, h2⟩
    · obtain rfl := Finset.mem_singleton.1 hs₀
      rw [ite_eq_right hs] at h1
      rw [ite_eq_left rfl] at h2
      exact Or.inr ⟨h1, h2⟩
  refine ⟨⟨fun t => head t ++ if t = s then [k - 1, k + 1] else [k + 1, k - 1], s, by simp,
    fun _ _ => rfl⟩, fun β hβ t ht => ?_, fun β hβ t ht => ?_, fun β hβ t ht u hu => ?_,
    fun β hβ u v => ?_, fun β hβ v => ?_⟩
  · have := (hmem t ht).head
    rcases hform β hβ t ht with e | e <;> rw [e, List.head?_append, this] <;> rfl
  · have H := hmem t ht
    have h1 := H.pred
    have h2 := H.succ
    have h3 : k - 1 ≠ k + 1 := by omega
    rcases hform β hβ t ht with e | e <;> rw [e, List.nodup_append]
    · refine ⟨H.nodup, by simp [h3], fun a ha b hb e => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact h1 (e ▸ ha)
      · exact h2 (e ▸ ha)
    · refine ⟨H.nodup, by simp [h3.symm], fun a ha b hb e => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact h2 (e ▸ ha)
      · exact h1 (e ▸ ha)
  · have H := hmem t ht
    have hne : head t ≠ [] := fun e => by have := H.head; rw [e] at this; cases this
    have h3 : u ∈ (head t).tail ∨ u = k - 1 ∨ u = k + 1 := by
      rcases hform β hβ t ht with e | e <;> rw [e, List.tail_append_of_ne_nil hne] at hu <;>
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu <;> tauto
    have h4 := H.sides u h3
    unfold SignOK
    rw [hr, hr]
    split_ifs at h4 ⊢ with h5 <;> exact_mod_cast h4
  · rw [Finset.sum_pair hs, Finset.sum_pair hs, tailInv]
    rcases htwo β hβ with ⟨e, e'⟩ | ⟨e, e'⟩ <;>
      rw [e, e', ec_append_of_last h.last, ec_append_of_last h'.last] <;> omega
  · rw [Finset.sum_pair hs]
    rcases htwo β hβ with ⟨e, e'⟩ | ⟨e, e'⟩
    · rw [e, e', lc_of_last (a := k + 1) (by simp), lc_of_last (a := k - 1) (by simp)]; omega
    · rw [e, e', lc_of_last (a := k - 1) (by simp), lc_of_last (a := k + 1) (by simp)]

theorem connects_centre (hk : 1 ≤ k) (hs : s ≠ s') :
    Connects {s, s'} (centreFam head {s, s'} k) {u | u = k - 1 ∨ u = k + 1} := by
  have h3 : k - 1 ≠ k + 1 := by omega
  have key : ∀ β ∈ centreFam head {s, s'} k, ∃ β' ∈ centreFam head {s, s'} k,
      ExchOn {s, s'} β β' (k - 1) (k + 1) := by
    have aux : ∀ β t t', ({t, t'} : Finset (Start ℕ)) = {s, s'} → t ≠ t' →
        (∀ x ∈ ({s, s'} : Finset (Start ℕ)), β x = head x ++
          if x = t then [k - 1, k + 1] else [k + 1, k - 1]) →
        ∃ β' ∈ centreFam head {s, s'} k, ExchOn {s, s'} β β' (k - 1) (k + 1) := by
      intro β t t' hT ht hβ
      have m1 : t ∈ ({s, s'} : Finset (Start ℕ)) := by rw [← hT]; simp
      have m2 : t' ∈ ({s, s'} : Finset (Start ℕ)) := by rw [← hT]; simp
      refine ⟨fun x => head x ++ if x = t' then [k - 1, k + 1] else [k + 1, k - 1],
        ⟨t', m2, fun _ _ => rfl⟩, h3, t', m2, t, m1, ?_, ?_, ?_, ?_, fun c hc h1 h2 => ?_⟩
      · rw [hβ t' m2, ite_eq_right ht.symm]; simp
      · rw [hβ t m1, ite_eq_left rfl]; simp
      · simp
      · simp [ht]
      · rw [← hT] at hc
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with h | h
        · exact absurd h h2
        · exact absurd h h1
    rintro β ⟨s₀, hs₀, hβ⟩
    rcases Finset.mem_insert.1 hs₀ with rfl | hs₀
    · exact aux β s₀ s' rfl hs hβ
    · obtain rfl := Finset.mem_singleton.1 hs₀
      exact aux β s₀ s (Finset.pair_comm _ _) hs.symm hβ
  intro β hβ u hu w hw
  obtain ⟨β', h1, h2⟩ := key β hβ
  rcases hu with rfl | rfl <;> rcases hw with rfl | rfl
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single ⟨β', h1, h2⟩
  · exact Relation.ReflTransGen.single ⟨β', h1, h2.symm⟩
  · exact Relation.ReflTransGen.refl

/-! ### Table `double:t-groups` -/

/-- The prefixes of `μ₁₂, …, μ₁₅`. -/
def oldTwelve : ℕ → List ℕ
  | 0 => [12, 1, 11, 2, 9, 4, 8]
  | 1 => [13, 2, 8, 4, 10, 3, 12, 1, 9]
  | 2 => [14, 1, 13, 3, 10, 2, 11]
  | _ => [15, 1, 14, 2, 12, 4, 11, 3, 9]

/-- The prefixes that replace those of `μ₁₂, …, μ₁₅`. -/
def newTwelve : ℕ → List ℕ
  | 0 => [12, 2, 11, 1, 9, 4, 8]
  | 1 => [13, 2, 8, 4, 10, 3, 9]
  | 2 => [14, 2, 10, 3, 11]
  | _ => [15, 1, 13, 3, 12, 4, 11, 2, 9]

/-- The prefixes of `μ₁₆, …, μ₁₉`. -/
def oldSixteen : ℕ → List ℕ
  | 0 => [16, 1, 13, 2, 15, 3, 11, 4, 12]
  | 1 => [17, 1, 16, 2, 14, 3, 12]
  | 2 => [18, 1, 15, 5, 12, 2, 17, 3, 14, 4, 13]
  | _ => [19, 1, 18, 2, 15, 4, 16, 3, 13]

/-- The prefixes that replace those of `μ₁₆, …, μ₁₉`. -/
def newSixteen : ℕ → List ℕ
  | 0 => [16, 2, 13, 1, 15, 3, 11, 4, 12]
  | 1 => [17, 3, 14, 2, 12]
  | 2 => [18, 2, 15, 5, 12, 3, 14, 4, 13]
  | _ => [19, 1, 17, 2, 15, 4, 16, 3, 13]

/-- The shift of the letters `X, P, Q, …, W` from the group with `H = 16` to the group with
`H = 16 + e`. -/
def shiftLetter (e u : ℕ) : ℕ := if u < 10 then u else u + e

/-- The prefix of the head `μ_j` in Table `double:t-groups`, where `j` is one of `T, U, V, W` in the
group with `H = j - j % 4`. -/
def oldPre (j : ℕ) : List ℕ :=
  if j < 16 then oldTwelve (j % 4) else (oldSixteen (j % 4)).map (shiftLetter (j - j % 4 - 16))

/-- The prefix that replaces `oldPre j`. -/
def newPre (j : ℕ) : List ℕ :=
  if j < 16 then newTwelve (j % 4) else (newSixteen (j % 4)).map (shiftLetter (j - j % 4 - 16))

theorem shiftLetter_strictMono (e : ℕ) : StrictMono (shiftLetter e) := by
  intro a b h
  simp only [shiftLetter]
  split_ifs <;> omega

theorem cods_map {f : ℕ → ℕ} (hf : StrictMono f) (w : List ℕ) :
    cods (w.map f) = (cods w).map (Prod.map f f) := by
  induction w with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l =>
      change (min (f a) (f b), max (f a) (f b)) :: cods ((b :: l).map f) = _
      rw [ih, ← hf.monotone.map_min, ← hf.monotone.map_max]
      rfl

/-- The facts about a pair of prefixes that are read off from Table `double:t-groups`. -/
theorem prefix_facts {j : ℕ} (hj : 12 ≤ j) : (newPre j).head? = some j ∧
    (∃ b, (oldPre j).getLast? = some b ∧ (newPre j).getLast? = some b) ∧ (newPre j).Nodup ∧
      (∀ u ∈ newPre j, u ∈ oldPre j ∨ (j % 4 = 3 ∧ u = j - 2)) := by
  have base : ∀ r < 4, (newTwelve r).head? = some (12 + r) ∧
      ((oldTwelve r).getLast?.isSome ∧ (oldTwelve r).getLast? = (newTwelve r).getLast?) ∧
      (newTwelve r).Nodup ∧ (∀ u ∈ newTwelve r, u ∈ oldTwelve r ∨ (r = 3 ∧ u = 13)) := by decide
  have base' : ∀ r < 4, (newSixteen r).head? = some (16 + r) ∧
      ((oldSixteen r).getLast?.isSome ∧ (oldSixteen r).getLast? = (newSixteen r).getLast?) ∧
      (newSixteen r).Nodup ∧ (∀ u ∈ newSixteen r, u ∈ oldSixteen r ∨ (r = 3 ∧ u = 17)) := by decide
  have hr : j % 4 < 4 := Nat.mod_lt _ (by omega)
  unfold oldPre newPre
  split_ifs with h
  · obtain ⟨h1, ⟨h2, h3⟩, h4, h5⟩ := base _ hr
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 h2
    refine ⟨by rw [h1]; congr 1; omega, ⟨b, hb, h3 ▸ hb⟩, h4, fun u hu => ?_⟩
    rcases h5 u hu with h6 | ⟨h6, h7⟩
    · exact Or.inl h6
    · exact Or.inr ⟨h6, by omega⟩
  · obtain ⟨h1, ⟨h2, h3⟩, h4, h5⟩ := base' _ hr
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 h2
    refine ⟨?_, ⟨shiftLetter (j - j % 4 - 16) b, by rw [List.getLast?_map, hb]; rfl,
      by rw [List.getLast?_map, ← h3, hb]; rfl⟩, h4.map (shiftLetter_strictMono _).injective,
      fun u hu => ?_⟩
    · rw [List.head?_map, h1, Option.map_some]
      congr 1
      simp only [shiftLetter]; split_ifs <;> omega
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hu
      rcases h5 x hx with h6 | ⟨h6, rfl⟩
      · exact Or.inl (List.mem_map_of_mem h6)
      · refine Or.inr ⟨h6, ?_⟩
        simp only [shiftLetter]; split_ifs <;> omega

/-- **Lemma `double:groups`, the inventory**: replacing the four prefixes in the complete group with
the number `H` decreases the inventory by `2 (1T + 1V)`, where `T = H` and `V = H + 2`. -/
theorem group_inventory {H : ℕ} (hH : 12 ≤ H) (hmod : H % 4 = 0) :
    ((List.range 4).flatMap fun r => cods (oldPre (H + r))).Perm
      (((List.range 4).flatMap fun r => cods (newPre (H + r))) ++
        [(1, H), (1, H), (1, H + 2), (1, H + 2)]) := by
  by_cases h : H = 12
  · subst h
    decide
  · have base : ((List.range 4).flatMap fun r => cods (oldSixteen r)).Perm
        (((List.range 4).flatMap fun r => cods (newSixteen r)) ++
          [(1, 16), (1, 16), (1, 18), (1, 18)]) := by decide
    have h1 := base.map (Prod.map (shiftLetter (H - 16)) (shiftLetter (H - 16)))
    rw [List.map_append, List.map_flatMap, List.map_flatMap] at h1
    have e1 : ∀ r ∈ List.range 4, cods (oldPre (H + r)) =
        (cods (oldSixteen r)).map (Prod.map (shiftLetter (H - 16)) (shiftLetter (H - 16))) := by
      intro r hr
      have := List.mem_range.1 hr
      rw [oldPre, ite_eq_right (by omega), cods_map (shiftLetter_strictMono _),
        show (H + r) % 4 = r by omega, show H + r - r - 16 = H - 16 by omega]
    have e2 : ∀ r ∈ List.range 4, cods (newPre (H + r)) =
        (cods (newSixteen r)).map (Prod.map (shiftLetter (H - 16)) (shiftLetter (H - 16))) := by
      intro r hr
      have := List.mem_range.1 hr
      rw [newPre, ite_eq_right (by omega), cods_map (shiftLetter_strictMono _),
        show (H + r) % 4 = r by omega, show H + r - r - 16 = H - 16 by omega]
    rw [List.flatMap_congr e1, List.flatMap_congr e2]
    have e3 : [((1 : ℕ), H), (1, H), (1, H + 2), (1, H + 2)] =
        [((1 : ℕ), (16 : ℕ)), (1, 16), (1, 18), (1, 18)].map
          (Prod.map (shiftLetter (H - 16)) (shiftLetter (H - 16))) := by
      have a1 : shiftLetter (H - 16) 16 = H := by
        simp only [shiftLetter]; split_ifs <;> omega
      have a2 : shiftLetter (H - 16) 18 = H + 2 := by
        simp only [shiftLetter]; split_ifs <;> omega
      have a3 : shiftLetter (H - 16) 1 = 1 := rfl
      simp [a1, a2, a3]
    rw [e3]
    exact h1

/-- **Lemma `double:groups`, the words**: if the prefix `oldPre j` of a head at `j⁻` is replaced by
`newPre j`, then the resulting word is a head at the same start with the same centre.  For
`j = W = H + 3` the letter `U = H + 1` must not occur in the head and must be different from the two
neighbours of the centre. -/
theorem IsHead.replace {j k : ℕ} {h : List ℕ} (H : IsHead (j, false) k h) (hj : 12 ≤ j)
    (hpre : oldPre j <+: h)
    (hU : j % 4 = 3 → j - 2 ∉ h ∧ j - 2 ≠ k - 1 ∧ j - 2 ≠ k + 1) :
    IsHead (j, false) k (newPre j ++ h.drop (oldPre j).length) := by
  obtain ⟨q, rfl⟩ := hpre
  rw [List.drop_left]
  obtain ⟨h1, ⟨b, h2, h3⟩, h4, h5⟩ := prefix_facts hj
  have hn := List.nodup_append.1 H.nodup
  have hnew : ∀ u ∈ newPre j ++ q, u ∈ oldPre j ++ q ∨ (j % 4 = 3 ∧ u = j - 2) := by
    intro u hu
    rcases List.mem_append.1 hu with hu | hu
    · exact (h5 u hu).imp_left (List.mem_append_left _)
    · exact Or.inl (List.mem_append_right _ hu)
  have hnd : (newPre j ++ q).Nodup := by
    refine List.nodup_append.2 ⟨h4, hn.2.1, fun a ha c hc e => ?_⟩
    subst e
    rcases h5 a ha with h6 | ⟨h6, h7⟩
    · exact hn.2.2 a h6 a hc rfl
    · exact (hU h6).1 (h7 ▸ List.mem_append_right _ hc)
  have hhead : (newPre j ++ q).head? = some j := by rw [List.head?_append, h1]; rfl
  refine ⟨hhead, ?_, hnd, fun hu => ?_, fun hu => ?_, fun u hu => ?_⟩
  · have h6 := H.last
    cases q with
    | nil => rw [List.append_nil] at h6 ⊢; rw [h3, ← h2, h6]
    | cons a q =>
      rw [List.getLast?_append_of_ne_nil _ (by simp)] at h6 ⊢
      exact h6
  · rcases hnew _ hu with h6 | ⟨h6, h7⟩
    · exact H.pred h6
    · exact (hU h6).2.1 h7.symm
  · rcases hnew _ hu with h6 | ⟨h6, h7⟩
    · exact H.succ h6
    · exact (hU h6).2.2 h7.symm
  · rcases hu with hu | hu
    · have hne : u ≠ j := by
        rintro rfl
        have e := List.eq_cons_of_mem_head? hhead
        rw [e] at hnd
        exact (List.nodup_cons.1 hnd).1 hu
      rcases hnew u (List.mem_of_mem_tail hu) with h6 | ⟨h6, h7⟩
      · have e := List.eq_cons_of_mem_head? H.head
        rw [e] at h6
        exact H.sides u (Or.inl ((List.mem_cons.1 h6).resolve_left hne))
      · change if false = true then j < u else u < j
        rw [ite_eq_right (by simp)]
        omega
    · exact H.sides u (Or.inr hu)

/-- The effect of the replacement on the number of occurrences of a pair. -/
theorem ec_replace {j u v : ℕ} {h : List ℕ} (hj : 12 ≤ j) (hpre : oldPre j <+: h) :
    ec (newPre j ++ h.drop (oldPre j).length) u v + ec (oldPre j) u v =
      ec h u v + ec (newPre j) u v := by
  obtain ⟨q, rfl⟩ := hpre
  rw [List.drop_left]
  obtain ⟨-, ⟨b, h2, h3⟩, -, -⟩ := prefix_facts hj
  rw [ec_append_of_last h2, ec_append_of_last h3]
  omega

end Eppdc.Double
