import SeedPolicy

/-! A real-valued version needs only summability of the averaged
tails. There is no separate integrability assumption at individual
seeds. -/
namespace Aloha.Reference
open MeasureTheory
open scoped ENNReal
noncomputable section

variable {X Ω : Type} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]

variable [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]

def averagedTail (plan : Ω → Policy X) (n : ℕ) :=
  ∫ s, (plan s).survival μ n ∂ν

omit [IsProbabilityMeasure ν] in
theorem averagedTail_nn (plan : Ω → Policy X) (n : ℕ) :
    0 ≤ averagedTail μ ν plan n :=
  integral_nonneg fun s => ((plan s).survival_bounds μ n).1

theorem mixed_finite (plan : Ω → Policy X) (m : JointQueries plan)
    (p : Summable (averagedTail μ ν plan)) :
    mixedTime μ ν plan = ENNReal.ofReal (∑' n, averagedTail μ ν plan n) := by
  rw [ENNReal.ofReal_tsum_of_nonneg (averagedTail_nn μ ν plan) p,mixedTime]
  refine tsum_congr fun n => ?_
  exact (ofReal_integral_eq_lintegral_ofReal (m.survival_integrable μ ν n)
    (Filter.Eventually.of_forall fun s => ((plan s).survival_bounds μ n).1)).symm

theorem independent_by_schedule [Schedule] (plan : Ω → Policy X) (m : JointQueries plan) :
    40 * μ Set.univ ≤ 21 * mixedTime μ ν plan :=
  mixed_by_schedule μ ν plan (fun n => (m.survival μ n).aemeasurable)

theorem average_by_schedule [Schedule] (plan : Ω → Policy X) (m : JointQueries plan)
    (p : Summable (averagedTail μ ν plan)) :
    40 * μ.real Set.univ ≤ 21 * ∑' n, averagedTail μ ν plan n := by
  have h := independent_by_schedule μ ν plan m
  rw [mixed_finite μ ν plan m p] at h
  have g : 0 ≤ ∑' n, averagedTail μ ν plan n := tsum_nonneg (averagedTail_nn μ ν plan)
  have e := ENNReal.toReal_mono (by finiteness) h
  simpa only [Measure.real,ENNReal.toReal_mul,ENNReal.toReal_ofReal g,
    ENNReal.toReal_ofNat] using e

#print axioms independent_by_schedule
#print axioms average_by_schedule
end
end Aloha.Reference
