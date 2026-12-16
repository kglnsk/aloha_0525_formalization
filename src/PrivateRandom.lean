import CertifiedInterval
import OrderedSample

/-! Independent marks are part of the packet position, never a shared
random variable. The public seed is averaged separately. -/
namespace Aloha.Reference
open MeasureTheory Poisson Real
open scoped ENNReal
noncomputable section

variable {X U Ω : Type} [MeasurableSpace X] [MeasurableSpace U] [MeasurableSpace Ω]
  (μ : Measure X) [IsFiniteMeasure μ] (ρ : Measure U) [IsProbabilityMeasure ρ]
  (ν : Measure Ω) [IsProbabilityMeasure ν]

omit [IsFiniteMeasure μ] in
theorem mark_mass : (μ.prod ρ) Set.univ = μ Set.univ := by
  simpa only [Set.univ_prod_univ, measure_univ, mul_one] using
    (Measure.prod_prod (μ := μ) (ν := ρ) Set.univ Set.univ)

/-- At any horizon, the integral defining the survival probability
is exactly the mixture over the unmarked Poisson input and the
conditional product law of the packet seeds. -/
theorem marked_survival (plan : Policy (X × U)) (k : ℕ) :
    plan.survival (μ.prod ρ) k =
      exp (-μ.real Set.univ) * ∑' n, markLevel μ ρ n (plan.alive (μ.prod ρ) k) := by
  rw [Policy.survival, expect, Measure.real, mark_mass, Measure.real]
  congr 1
  refine tsum_congr fun n => ?_
  rw [show plan.alive (μ.prod ρ) k = _ from funext (plan.open_all _ (le_refl k))]
  exact marked_level μ ρ (plan.mask (words [] k)) n _

theorem marked_bound (plan : Ω → Policy (X × U)) (m : JointQueries plan) :
    40 * μ Set.univ ≤ 21 * mixedTime (μ.prod ρ) ν plan := by
  simpa only [mark_mass] using independent_bound (μ.prod ρ) ν plan m

theorem private_interval (A : ℝ) (plan : Ω → Policy (ℝ × U)) (m : JointQueries plan) :
    40 * ENNReal.ofReal A ≤ 21 * mixedTime ((intervalIntensity A).prod ρ) ν plan := by
  simpa only [interval_mass] using marked_bound (intervalIntensity A) ρ ν plan m

/-- The nonnegative series is written out to distinguish the two
kinds of independence. Here ν is used once for the whole run. -/
theorem two_stage_bound (A : ℝ) (ha : 0 ≤ A) (plan : Ω → Policy (ℝ × U))
    (m : JointQueries plan) :
    40 * ENNReal.ofReal A ≤ 21 * ∑' k : ℕ, ∫⁻ ω,
      ENNReal.ofReal (exp (-A) * ∑' n, markLevel (intervalIntensity A) ρ n
        ((plan ω).alive ((intervalIntensity A).prod ρ) k)) ∂ν := by
  have b := private_interval ρ ν A plan m
  simp only [mixedTime, marked_survival, interval_real A ha] at b
  exact b

/-- Completing the base measure allows all Lebesgue measurable
position sets. Joint measurability is in the product of the public
seed space and the completed position space. -/
theorem completed_interval (A : ℝ)
    (plan : Ω → Policy (NullMeasurableSpace ℝ (intervalIntensity A))) (m : JointQueries plan) :
    40 * ENNReal.ofReal A ≤ 21 * mixedTime (intervalIntensity A).completion ν plan := by
  let _ : IsFiniteMeasure (intervalIntensity A).completion :=
    ⟨measure_lt_top (intervalIntensity A) Set.univ⟩
  rw [← interval_mass A]
  exact independent_bound (intervalIntensity A).completion ν plan m

#print axioms two_stage_bound
#print axioms completed_interval
end
end Aloha.Reference
