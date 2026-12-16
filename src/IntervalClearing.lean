import SeedTime

/-! Specialization to unit intensity on the interval [0,A]. Each
query is a measurable subset of ℝ. The intensity outside [0,A] is zero.
In particular, the stopping rule counts only unexamined length inside
the interval. -/
namespace Aloha.Reference
open MeasureTheory
open scoped ENNReal
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
  (A : ℝ) (ha : 0 ≤ A)

abbrev intervalIntensity (A : ℝ) : Measure ℝ := volume.restrict (Set.Icc 0 A)

theorem interval_mass : intervalIntensity A Set.univ = ENNReal.ofReal A := by
  rw [intervalIntensity,Measure.restrict_apply_univ,Real.volume_Icc,sub_zero]

include ha in
theorem interval_real : (intervalIntensity A).real Set.univ = A := by
  rw [Measure.real,interval_mass,ENNReal.toReal_ofReal ha]

variable [Schedule]

include ha in
theorem interval_by_schedule (plan : Policy ℝ)
    (p : Summable (plan.survival (intervalIntensity A))) :
    40 * A ≤ 21 * plan.mean (intervalIntensity A) := by
  simpa only [interval_real A ha] using clearing_by_schedule (intervalIntensity A) plan p

include ha in
theorem interval_average_by_schedule (plan : Ω → Policy ℝ) (m : JointQueries plan)
    (p : Summable (averagedTail (intervalIntensity A) ν plan)) :
    40 * A ≤ 21 * ∑' n, averagedTail (intervalIntensity A) ν plan n := by
  simpa only [interval_real A ha] using average_by_schedule (intervalIntensity A) ν plan m p

theorem interval_extended_by_schedule (plan : Policy ℝ) :
    40 * ENNReal.ofReal A ≤ 21 * plan.expectedTime (intervalIntensity A) := by
  simpa only [interval_mass] using extended_by_schedule (intervalIntensity A) plan

theorem interval_mixed_by_schedule (plan : Ω → Policy ℝ) (m : JointQueries plan) :
    40 * ENNReal.ofReal A ≤ 21 * mixedTime (intervalIntensity A) ν plan := by
  simpa only [interval_mass] using independent_by_schedule (intervalIntensity A) ν plan m

#print axioms interval_by_schedule
#print axioms interval_average_by_schedule
#print axioms interval_mixed_by_schedule
end
end Aloha.Reference
