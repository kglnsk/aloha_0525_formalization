import NormalCore
import LogChecks

namespace Aloha.Normal
open Real Price
noncomputable section

theorem logNode {r : Numeric.Row} (h : r ∈ Numeric.rows) :
    log (Z r.n.a r.n.ell0 r.n.ell1 (clock r.n.a)) ≤ r.z := by
  have c := Numeric.logChecked h
  have h' := c
  simp only [Numeric.normalTest,Bool.and_eq_true,decide_eq_true_eq] at h'
  have a : 0 < (r.n.a:ℝ) := by
    have p := (Rat.cast_lt (K:=ℝ)).mpr h'.2.1
    simp [lam] at p
    exact_mod_cast p
  exact (log_le_iff_le_exp (Z_pos a (clock_nn _))).mpr (node c)

#print axioms logNode
end
end Aloha.Normal
