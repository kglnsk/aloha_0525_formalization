import Nodes

/-! Exact mesh, including the knot at a=1 for min(a,1). -/
namespace Aloha.Numeric

def knots : List Rat :=
  [4/100,16/100,4/10,13/20,1,122/100,L,15/10,L2,cap,43/10]

def edge (x y : Node) : Bool :=
  decide (x.a < y.a) && knots.all (fun z => decide (z ≤ x.a ∨ y.a ≤ z))

def chain (x : Node) : List Node → Bool
  | [] => decide (x.a = high)
  | y :: ys => edge x y && chain y ys

def pairs (nodes : List Node) := nodes.zip nodes.tail
def panels := pairs nodes

set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
theorem mesh : chain node000 (node001 :: nodes.drop 2) = true := by decide +kernel
theorem startNode : node000.a = low := by decide +kernel
theorem rowCount : nodes.length = 110 := by decide +kernel
theorem panelCount : panels.length = 109 := by decide +kernel

theorem memPair {x y : Node} {s : List Node} (h : (x,y) ∈ pairs s) :
    x ∈ s ∧ y ∈ s := by
  induction s with
  | nil => simp [pairs] at h
  | cons a xs ih =>
    cases xs with
    | nil => simp [pairs] at h
    | cons b ys =>
      change (x,y) ∈ (a,b) :: pairs (b::ys) at h
      rcases List.mem_cons.mp h with e|e
      · cases e
        simp
      · exact ⟨List.mem_cons_of_mem _ (ih e).1,List.mem_cons_of_mem _ (ih e).2⟩

theorem edgeOfPair {x y a : Node} {xs : List Node} (h : chain a xs = true)
    (u : (x,y) ∈ pairs (a::xs)) : edge x y = true := by
  induction xs generalizing a with
  | nil => simp [pairs] at u
  | cons b ys ih =>
    change (x,y) ∈ (a,b) :: pairs (b::ys) at u
    rcases Bool.and_eq_true _ _ |>.mp h with ⟨w,z⟩
    rcases List.mem_cons.mp u with e|e
    · cases e
      exact w
    · exact ih z e

theorem panelEdge {x y : Node} (h : (x,y) ∈ panels) : edge x y = true :=
  edgeOfPair mesh h
#print axioms mesh
end Aloha.Numeric
