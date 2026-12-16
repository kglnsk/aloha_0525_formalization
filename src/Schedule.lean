import ScalarModel

/-! The numerical input to the analytic proof. A profile is a single
choice for each length shared across all prefixes, exteriors and
population levels. No assumption here refers to a protocol. -/
namespace Aloha
open Pricing
noncomputable section

class Schedule where
  row : ℝ → Profile
  zero : (row 0).ell0 = 0 ∧ (row 0).ell1 = 0 ∧
    Normal.Z 0 (row 0).ell0 (row 0).ell1 (Normal.clock 0) = 1
  logs : ∀ a, (row a).ell0 ≤ 13 ∧ (row a).ell1 ≤ 13
  tests : ∀ a, 0 < a → Scalar.Tests a (row a)

end
end Aloha
