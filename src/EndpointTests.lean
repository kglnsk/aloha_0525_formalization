import PanelData

/-! Affine point inequalities that depend on h. For each endpoint,
the error allowance and the fee cap come from this same panel. -/
namespace Aloha.Numeric

def pointTest (l r : Rat) (u : Row) : Bool :=
  let v := budget l r u
  decide (feeMax r+u.n.G1/2 ≤ v ∧ beta+u.n.G1 ≤ v ∧
    2*(delta+eta)-psi-2*J ≤ v)

def bothPoints (g : Row × Row) : Bool :=
  pointTest g.1.n.a g.2.n.a g.1 && pointTest g.1.n.a g.2.n.a g.2

set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
theorem pointChecks : gaps.all bothPoints = true := by decide +kernel

theorem pointChecked {x y : Row} (m : (x,y) ∈ gaps) :
    pointTest x.n.a y.n.a x = true ∧ pointTest x.n.a y.n.a y = true :=
  by
    have e : bothPoints (x,y) = true := List.all_eq_true.mp pointChecks (x,y) m
    simp only [bothPoints,Bool.and_eq_true] at e
    exact e

#print axioms pointChecks
end Aloha.Numeric
