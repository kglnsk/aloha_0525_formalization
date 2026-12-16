import StoppingLaw
import AdaptiveRandom

/-! Extended expectations via bounded stopping. Public randomness is
averaged independently of the input. All packet seeds are already
part of the mark coordinate. -/
namespace Aloha.Reference
open MeasureTheory Access Poisson Finset
open scoped ENNReal Classical
noncomputable section

variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω]

namespace Stopped
variable (p : Stopped X) (μ : Measure X) [IsFiniteMeasure μ]

def duration : ℝ≥0∞ := ⨆ n, ENNReal.ofReal (p.elapsed μ n)
def deliveries : ℝ≥0∞ := ⨆ n, ENNReal.ofReal (p.successes μ n)

theorem extended : 40 * p.deliveries μ ≤ 21 * p.duration μ := by
  rw [duration,deliveries,ENNReal.mul_iSup,ENNReal.mul_iSup]
  refine iSup_mono fun n => ?_
  have h := ENNReal.ofReal_le_ofReal (p.finite_bound μ n)
  simpa only [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 40),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 21),ENNReal.ofReal_ofNat] using h

variable (ν : Measure Ω) (plan : Ω → Stopped X)

def expectedDuration := ∫⁻ ω, (plan ω).duration μ ∂ν
def expectedDeliveries := ∫⁻ ω, (plan ω).deliveries μ ∂ν

theorem Joint.measurable (m : Joint plan) :
    Measurable (fun ω => (plan ω).duration μ) ∧ Measurable (fun ω => (plan ω).deliveries μ) :=
  ⟨Measurable.iSup fun n => (m.counts μ n).1.ennreal_ofReal,
    Measurable.iSup fun n => (m.counts μ n).2.ennreal_ofReal⟩

theorem Joint.commute (m : Joint plan) :
    expectedDuration μ ν plan =
      ⨆ n, ∫⁻ ω, ENNReal.ofReal ((plan ω).elapsed μ n) ∂ν ∧
    expectedDeliveries μ ν plan =
      ⨆ n, ∫⁻ ω, ENNReal.ofReal ((plan ω).successes μ n) ∂ν :=
  ⟨lintegral_iSup (fun n => (m.counts μ n).1.ennreal_ofReal)
    fun _ _ e ω => ENNReal.ofReal_le_ofReal (((plan ω).mono μ).1 e),
   lintegral_iSup (fun n => (m.counts μ n).2.ennreal_ofReal)
    fun _ _ e ω => ENNReal.ofReal_le_ofReal (((plan ω).mono μ).2 e)⟩

theorem randomized (m : Joint plan) :
    40 * expectedDeliveries μ ν plan ≤ 21 * expectedDuration μ ν plan := by
  obtain ⟨mt,md⟩ := m.measurable μ plan
  rw [expectedDuration,expectedDeliveries,← lintegral_const_mul 40 md,← lintegral_const_mul 21 mt]
  exact lintegral_mono fun ω => (plan ω).extended μ

theorem integrable_stop (m : Joint plan) (p : expectedDuration μ ν plan ≠ ∞) :
    40 * (expectedDeliveries μ ν plan).toReal ≤ 21 * (expectedDuration μ ν plan).toReal := by
  have b := ENNReal.toReal_mono (by finiteness) (randomized μ ν plan m)
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofNat] using b

end Stopped

theorem Adaptive.stopped (g : Adaptive Ω X) (μ : Measure X) [IsFiniteMeasure μ]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (stop : Ω → History → Prop)
    (m : ∀ h, MeasurableSet {ω | stop ω h}) :
    let plan := fun ω => Stopped.mk (g.policy ω) (stop ω)
    40 * Stopped.expectedDeliveries (μ.prod coins) ν plan ≤
      21 * Stopped.expectedDuration (μ.prod coins) ν plan :=
  Stopped.randomized _ _ _ ⟨g.queries,m⟩

#print axioms Stopped.integrable_stop
#print axioms Adaptive.stopped
end
end Aloha.Reference
