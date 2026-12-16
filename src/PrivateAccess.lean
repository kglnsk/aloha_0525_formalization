import SampleIdentity
import CausalHistory

/-! Marked access with a completed position space or a completed
product, and the explicit two-stage law of the first hitting time. -/
namespace Aloha.Reference
open MeasureTheory Access Poisson Finset
open scoped ENNReal Classical
noncomputable section

variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω]
variable {Y : Type} [MeasurableSpace Y]


variable {U : Type} [MeasurableSpace U] (ρ : Measure U) [IsProbabilityMeasure ρ]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (A : ℝ)

/-- The base interval is completed before attaching private marks. -/
theorem completed_base
    (q : Ω → Policy (NullMeasurableSpace ℝ (intervalIntensity A) × U)) (m : JointQueries q) :
    40 * ENNReal.ofReal A ≤ 21 * mixedTime ((intervalIntensity A).completion.prod ρ) ν q := by
  let _ : IsFiniteMeasure (intervalIntensity A).completion :=
    ⟨measure_lt_top (intervalIntensity A) Set.univ⟩
  rw [← interval_mass A]
  exact marked_bound (intervalIntensity A).completion ρ ν q m

/-- Alternatively the whole marked intensity may be completed. -/
theorem completed_product
    (q : Ω → Policy (NullMeasurableSpace (ℝ × U) ((intervalIntensity A).prod ρ)))
    (m : JointQueries q) :
    40 * ENNReal.ofReal A ≤ 21 * mixedTime ((intervalIntensity A).prod ρ).completion ν q := by
  let _ : IsFiniteMeasure ((intervalIntensity A).prod ρ).completion :=
    ⟨measure_lt_top ((intervalIntensity A).prod ρ) Set.univ⟩
  rw [← interval_mass A,← mark_mass (intervalIntensity A) ρ]
  exact independent_bound ((intervalIntensity A).prod ρ).completion ν q m

namespace Canonical

omit [IsProbabilityMeasure ν] in
theorem two_stage_mean (ha : 0 ≤ A) (q : Ω → Policy (ℝ × U)) (m : JointQueries q) :
    let μ := (intervalIntensity A).prod ρ
    (∫⁻ z, (fixed μ).hit (fun ω => (q ω).certify μ) z ∂ν.prod (vectors μ)) =
      ∑' k : ℕ, ∫⁻ ω,
      ENNReal.ofReal (Real.exp (-A) * ∑' n, markLevel (intervalIntensity A) ρ n
        ((q ω).alive ((intervalIntensity A).prod ρ) k)) ∂ν := by
  dsimp only
  rw [mixed_identity _ ν q m]
  simp only [mixedTime,marked_survival,interval_real A ha]

theorem stable {p : Ω → Stopped (ℝ × U)} (m : Stopped.Joint p)
    {r : ℝ} (l : 0 ≤ r) (a : Causal p r)
    (s : (halfLine ρ).smallInProbability ν p r) : r ≤ 21/40 :=
  (halfLine ρ).stable_probability ν m l a s

theorem capacity_decimal : fullRate.toReal ≤ (0.525 : ℝ) := by
  have t := ENNReal.toReal_mono (by finiteness) full_rate
  norm_num [ENNReal.toReal_div] at t ⊢
  linarith

#print axioms completed_product
#print axioms two_stage_mean
#print axioms stable
#print axioms capacity_decimal
end Canonical
end
end Aloha.Reference
