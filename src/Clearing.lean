import FiniteEstimate

/-! No tree, potential, or local estimate remains as an assumption.
The deterministic input is an arbitrary measurable query at each
ternary history. -/
namespace Aloha.Reference
open MeasureTheory
noncomputable section

variable {X Ω : Type} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]

theorem clearing_by_schedule [Schedule] (plan : Policy X)
    (endTime : Summable (plan.survival μ)) :
    40 * μ.real Set.univ ≤ 21 * plan.mean μ :=
  finite_estimate.deterministic μ plan endTime

theorem rate_of_clearing {a t : ℝ} (p : 0 ≤ a) (h : 40 * a ≤ 21 * t) :
    a / t ≤ (21 / 40 : ℝ) := by
  by_cases u : 0 < t
  · exact (div_le_iff₀ u).mpr (by linarith only [h])
  exact (div_nonpos_of_nonneg_of_nonpos p (le_of_not_gt u)).trans (by norm_num)

theorem rate_by_schedule [Schedule] (plan : Policy X)
    (endTime : Summable (plan.survival μ)) :
    μ.real Set.univ / plan.mean μ ≤ (21 / 40 : ℝ) :=
  rate_of_clearing measureReal_nonneg (clearing_by_schedule μ plan endTime)

#print axioms clearing_by_schedule
#print axioms rate_by_schedule
end
end Aloha.Reference
