import IntervalClearing
import VerifiedSchedule

/-! The finite clearing bound with the numerical witness discharged.
These public statements do not take a schedule or a finite-tree
estimate as input. The packet intensity is a finite measure. -/
namespace Aloha.Reference
open MeasureTheory
open scoped ENNReal
noncomputable section

variable {X Ω : Type} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]

theorem clearing_bound (plan : Policy X) (p : Summable (plan.survival μ)) :
    40 * μ.real Set.univ ≤ 21 * plan.mean μ := by
  let _ := Certificate.schedule
  exact clearing_by_schedule μ plan p

theorem clearing_rate (plan : Policy X) (p : Summable (plan.survival μ)) :
    μ.real Set.univ / plan.mean μ ≤ (21 / 40 : ℝ) :=
  rate_of_clearing measureReal_nonneg (clearing_bound μ plan p)

theorem extended_bound (plan : Policy X) :
    40 * μ Set.univ ≤ 21 * plan.expectedTime μ := by
  let _ := Certificate.schedule
  exact extended_by_schedule μ plan

variable [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]

/-- Independent seed, integrated conditional means. -/
theorem randomized_bound (plan : Ω → Policy X)
    (endTime : ∀ᵐ s ∂ν, Summable ((plan s).survival μ))
    (p : Integrable (fun s => (plan s).mean μ) ν) :
    40 * μ.real Set.univ ≤ 21 * ∫ s, (plan s).mean μ ∂ν := by
  let _ := Certificate.schedule
  exact randomized_by_schedule μ ν plan endTime p

/-- Independent seed, joint measurability, possibly infinite mean. -/
theorem independent_bound (plan : Ω → Policy X) (m : JointQueries plan) :
    40 * μ Set.univ ≤ 21 * mixedTime μ ν plan := by
  let _ := Certificate.schedule
  exact independent_by_schedule μ ν plan m

theorem average_bound (plan : Ω → Policy X) (m : JointQueries plan)
    (p : Summable (averagedTail μ ν plan)) :
    40 * μ.real Set.univ ≤ 21 * ∑' n, averagedTail μ ν plan n := by
  let _ := Certificate.schedule
  exact average_by_schedule μ ν plan m p

#print axioms clearing_bound
#print axioms randomized_bound
#print axioms independent_bound
end
end Aloha.Reference
