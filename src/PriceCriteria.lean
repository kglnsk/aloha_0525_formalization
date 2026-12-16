import AllDegrees

/-! Matrix requirements on a single real profile, independent of the mesh. -/
namespace Aloha.Pricing
open Numeric Matrix
noncomputable section

structure Certified (n : Profile) : Prop where
  basic : Basic n
  rows : ∀ (b r : Bool) {v m : ℝ}, 0 ≤ v → v ≤ 1 → Graph.Grid m →
    Conditions b r m (prices n b v)

structure Matrices (b r : Bool) (m : ℝ) (p : Quote) : Prop where
  g : 0 ≤ p.g
  A : 0 ≤ diag b r m p
  G : 0 ≤ p.Gbase
  d : p.d ≤ Y b r m p
  upper : P b r m p ≤ Price.delta - p.d
  degree : (j r+m)*P b r m p^2 ≤ 2*p.g*diag b r m p
  cross : P b r m p^2 ≤ p.g*p.Gbase

theorem Certified.matrices {n : Profile} (h : Certified n) (b r : Bool) {v m : ℝ}
    (l : 0 ≤ v) (u : v ≤ 1) (hm : Graph.Grid m) : Matrices b r m (prices n b v) := by
  have z := h.rows b r l u hm
  have e := basePrice h.basic b l u
  refine ⟨z.cone.gamma,z.cone.diagonal,e.cone.diagonal,z.y,
    max_le (sub_le_sub_left z.y _) (sub_nonneg.mpr e.d),?_,?_⟩
  · unfold P
    linarith only [z.cone.determinant]
  · have c := e.cone.weaken zero_le_one (sub_le_sub_left z.y Price.delta)
    simpa [P] using c.determinant

end
end Aloha.Pricing
