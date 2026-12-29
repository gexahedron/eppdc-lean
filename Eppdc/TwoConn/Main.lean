module

public import Eppdc.TwoConn.HTwo
public import Eppdc.TwoConn.HCut

/-!
# The 2-connected case (Proposition `ind:twoconn`)
-/

@[expose] public section

namespace Eppdc.TwoConn

open SimpleGraph

/-- **Proposition `ind:twoconn`.**  Assume `(ind:IH)`.  If the graph induced on `W` is `2`-connected
and has at least seven vertices, then it has a flexible order whose smallest vertex is the eligible
vertex `x`.  The first two hypotheses are the closed statements proved by computation, the third one
is `prop:dense` (ii). -/
theorem twoConn.{u} (hseven : SevenStatement) (hpaw : PawRelaxedStatement)
    (hdense : DenseTwoStatement.{u})
    {V : Type u} [DecidableEq V] (G : SimpleGraph V) (W : Finset V) (x : V)
    (_hG : (G.induce (W : Set V)).Connected) (h7 : 7 ≤ W.card)
    (h2 : ∀ v ∈ W, (G.induce {w | w ∈ W ∧ w ≠ v}).Connected)
    (hx : Eligible G W x) (ih : RootBelow.{u} W.card) :
    HasFlexibleOrderFrom G W x := by
  have h2' : ∀ v ∈ W, Conn G (W.erase v) := fun v hv =>
    conn_of_connected (h2 v hv) (by ext w; simp [and_comm])
  obtain ⟨hxW, -, hxn⟩ := hx
  by_cases hcut : ∀ v ∈ W.erase x, Conn G ((W.erase x).erase v)
  · exact hasFlexibleOrderFrom_Htwo hseven hdense ih h7 hxW hxn h2' hcut
  · push Not at hcut
    obtain ⟨c, hc, hcc⟩ := hcut
    exact hasFlexibleOrderFrom_Hcut hpaw ih h7 hxW hxn h2' hc hcc

end Eppdc.TwoConn
