import AllDegrees
import MeshData

/-! No continuous interval is skipped by the 109 adjacent panels. -/
namespace Aloha.Pricing
open Numeric Matrix
noncomputable section

theorem coverAux {a : ℝ} {x y : Node} {xs : List Node} (h : chain x (y::xs) = true)
    (lo : (x.a:ℝ) ≤ a) (hi : a ≤ (high:ℝ)) :
    ∃ l r, (l,r) ∈ pairs (x::y::xs) ∧ (l.a:ℝ) ≤ a ∧ a ≤ (r.a:ℝ) := by
  induction xs generalizing x y with
  | nil =>
    simp only [chain,Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨x,y,List.mem_cons_self,lo,by rwa [h.2]⟩
  | cons z zs ih =>
    by_cases c : a ≤ (y.a:ℝ)
    · exact ⟨x,y,List.mem_cons_self,lo,c⟩
    obtain ⟨l,r,mem,h1,h2⟩ := ih (Bool.and_eq_true _ _ |>.mp h).2 (le_of_not_ge c)
    exact ⟨l,r,List.mem_cons_of_mem _ mem,h1,h2⟩

theorem leftRight {l r : Node} (p : (l,r) ∈ panels) : (l.a:ℝ) < r.a := by
  exact Rat.cast_lt.mpr <| of_decide_eq_true (Bool.and_eq_true _ _ |>.mp (panelEdge p)).1

theorem noSkip {l r : Node} (p : (l,r) ∈ panels) {z : ℚ} (hz : z ∈ knots) :
    (z:ℝ) ≤ l.a ∨ (r.a:ℝ) ≤ z := by
  have h := List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp (panelEdge p)).2 _ hz
  simpa using h

theorem cover {a : ℝ} (lo : 1/20000 ≤ a) (hi : a ≤ 7) :
    ∃ l r t, (l,r) ∈ panels ∧ 0 ≤ t ∧ t ≤ 1 ∧ a = (segment (profile l) (profile r) t).a := by
  obtain ⟨l,r,mem,x,y⟩ := coverAux (a:=a) mesh
    (by simpa [startNode,low] using lo) (by simpa [high] using hi)
  have p : (l,r) ∈ panels := mem
  have pos := sub_pos.mpr (leftRight p)
  refine ⟨l,r,(a-l.a)/(r.a-l.a),p,div_nonneg (sub_nonneg.mpr x) pos.le,
    (div_le_one pos).mpr (by linarith),?_⟩
  simp only [segment,profile,lerp]
  field_simp
  ring

#print axioms cover
end
end Aloha.Pricing
