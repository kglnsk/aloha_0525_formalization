import ExpectedTime

/-! No finiteness hypothesis on clearance time is needed when using
extended expectations. For independent randomization the integrand
at each seed is the conditional tail for the same Poisson law. -/
namespace Aloha.Reference
open MeasureTheory
open scoped ENNReal
noncomputable section

variable {X Ω : Type} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]

theorem extended_by_schedule [Schedule] (plan : Policy X) :
    40 * μ Set.univ ≤ 21 * plan.expectedTime μ := by
  by_cases p : plan.expectedTime μ = ∞
  · rw [p,ENNReal.mul_top (by norm_num)]
    exact le_top
  have g := (plan.finite_iff_summable μ).mp p
  have z := ENNReal.ofReal_le_ofReal (clearing_by_schedule μ plan g)
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 40),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 21),
    Measure.real,ENNReal.ofReal_toReal (measure_ne_top μ _),← plan.expected_finite μ g] at z
  norm_num at z
  exact z

variable [MeasurableSpace Ω] (ν : Measure Ω)

/-- Sum of the probabilities of noncompletion at the successive
horizons, each averaged over the independent seed. -/
def mixedTime (plan : Ω → Policy X) : ℝ≥0∞ :=
  ∑' n, ∫⁻ s, ENNReal.ofReal ((plan s).survival μ n) ∂ν

omit [IsFiniteMeasure μ] in
theorem mixedTime_eq (plan : Ω → Policy X)
    (m : ∀ n, AEMeasurable (fun s => (plan s).survival μ n) ν) :
    mixedTime μ ν plan = ∫⁻ s, (plan s).expectedTime μ ∂ν :=
  (lintegral_tsum (fun n => (m n).ennreal_ofReal)).symm

variable [IsProbabilityMeasure ν]

theorem mixed_by_schedule [Schedule] (plan : Ω → Policy X)
    (m : ∀ n, AEMeasurable (fun s => (plan s).survival μ n) ν) :
    40 * μ Set.univ ≤ 21 * mixedTime μ ν plan := by
  have z : (∫⁻ _ : Ω, 40 * μ Set.univ ∂ν) ≤ ∫⁻ s, 21 * (plan s).expectedTime μ ∂ν :=
    lintegral_mono fun s => extended_by_schedule μ (plan s)
  rw [lintegral_const,show ν Set.univ = 1 from measure_univ,mul_one,lintegral_const_mul' _ _ (by norm_num)] at z
  rw [mixedTime_eq μ ν plan m]
  exact z

#print axioms extended_by_schedule
#print axioms mixed_by_schedule
end
end Aloha.Reference
