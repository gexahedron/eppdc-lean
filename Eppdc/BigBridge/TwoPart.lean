module

public import Eppdc.Star.Cases
public import Eppdc.Branch.Glue

/-!
# Two units at a vertex

`twoPartStar`: the two cases of Lemma `lem:star` that the last part of Lemma `lem:glue` uses, that is,
the hypothesis `Branch.TwoPartStar` of `Branch.isFlexible_glue_triangle`.
-/

@[expose] public section

namespace Eppdc.BigBridge

open Eppdc Eppdc.Star Eppdc.Branch

universe u

/-- **The cases of Lemma `lem:star` used for a triangle in Lemma `lem:glue`.**  One double unit on the
left of `v` and one unit on the right: if the right unit is double, this is case (i) with
`l = r = 2`; if it is single and fully linked, this is the reverse of case (iii). -/
theorem twoPartStar : Branch.TwoPartStar.{u} := by
  intro V _ E v L R hL hR 𝔘 hcover hLne hRne _ hedge hleft hright hU h
  have hv : v ∈ E.verts := hL (Finset.mem_insert_self _ _)
  rcases h with ⟨𝔙, h𝔙⟩ | ⟨𝔙, h𝔙⟩
  · exact isFlexible_star_equal (Arrangement.ofTwo hv hLne hRne hcover hleft hright hedge
      (Or.inr rfl) (Or.inr rfl) hL hR hU h𝔙)
  · exact isFlexible_star_one_double_reverse (Arrangement.ofTwo hv hLne hRne hcover hleft hright
      hedge (Or.inr rfl) (Or.inl rfl) hL hR hU (Or.inr h𝔙)) (X := Sum.inr 0) h𝔙

end Eppdc.BigBridge
