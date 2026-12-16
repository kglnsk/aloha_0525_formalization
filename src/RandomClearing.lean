import Clearing

/-! A random seed selects a measurable policy before packets are
sampled. Each conditional mean uses the same intensity measure. -/
namespace Aloha.Reference
open MeasureTheory
noncomputable section

variable {X Ω : Type} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]

variable [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]

theorem randomized_by_schedule [Schedule] (plan : Ω → Policy X)
    (endTime : ∀ᵐ s ∂ν, Summable ((plan s).survival μ))
    (p : Integrable (fun s => (plan s).mean μ) ν) :
    40 * μ.real Set.univ ≤ 21 * ∫ s, (plan s).mean μ ∂ν :=
  finite_estimate.randomized μ ν plan endTime p

theorem random_rate_by_schedule [Schedule] (plan : Ω → Policy X)
    (endTime : ∀ᵐ s ∂ν, Summable ((plan s).survival μ))
    (p : Integrable (fun s => (plan s).mean μ) ν) :
    μ.real Set.univ / (∫ s, (plan s).mean μ ∂ν) ≤ (21 / 40 : ℝ) :=
  rate_of_clearing measureReal_nonneg (randomized_by_schedule μ ν plan endTime p)

#print axioms randomized_by_schedule
#print axioms random_rate_by_schedule
end
end Aloha.Reference
