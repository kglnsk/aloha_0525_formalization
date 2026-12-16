import CertifiedClearing

/-! Unit-rate Poisson input on [0,A], with arbitrary measurable
queries and ternary feedback. Only the finite clearing problem is
addressed here. -/
namespace Aloha.Reference
open MeasureTheory
open scoped ENNReal
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
  (A : ℝ) (ha : 0 ≤ A)

include ha in
theorem interval_bound (plan : Policy ℝ)
    (p : Summable (plan.survival (intervalIntensity A))) :
    40 * A ≤ 21 * plan.mean (intervalIntensity A) := by
  simpa only [interval_real A ha] using clearing_bound (intervalIntensity A) plan p

theorem interval_extended (plan : Policy ℝ) :
    40 * ENNReal.ofReal A ≤ 21 * plan.expectedTime (intervalIntensity A) := by
  simpa only [interval_mass] using extended_bound (intervalIntensity A) plan

/-- The expected time is allowed to be infinite. The only policy
assumption is joint measurability of each query in seed and position. -/
theorem interval_randomized (plan : Ω → Policy ℝ) (m : JointQueries plan) :
    40 * ENNReal.ofReal A ≤ 21 * mixedTime (intervalIntensity A) ν plan := by
  simpa only [interval_mass] using independent_bound (intervalIntensity A) ν plan m

include ha in
theorem interval_average (plan : Ω → Policy ℝ) (m : JointQueries plan)
    (p : Summable (averagedTail (intervalIntensity A) ν plan)) :
    40 * A ≤ 21 * ∑' n, averagedTail (intervalIntensity A) ν plan n := by
  simpa only [interval_real A ha] using average_bound (intervalIntensity A) ν plan m p

include ha in
/-- Decimal notation here denotes the exact rational 21/40 in ℝ. -/
theorem interval_rate (plan : Ω → Policy ℝ) (m : JointQueries plan)
    (p : Summable (averagedTail (intervalIntensity A) ν plan)) :
    A / (∑' n, averagedTail (intervalIntensity A) ν plan n) ≤ (0.525 : ℝ) := by
  rw [show (0.525 : ℝ) = 21 / 40 by norm_num]
  exact rate_of_clearing ha (interval_average ν A ha plan m p)

#print axioms interval_bound
#print axioms interval_randomized
#print axioms interval_average
#print axioms interval_rate
end
end Aloha.Reference
