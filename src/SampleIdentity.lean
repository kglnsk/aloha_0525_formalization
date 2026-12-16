import ClearingIdentity

/-! Identification of the original tail formula, the general
Poisson expectation and the expectation on an actual probability
space. This also applies when the duration has infinite mean. -/
namespace Aloha.Reference
open MeasureTheory Access Poisson Finset
open scoped ENNReal Classical
noncomputable section

variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω]
variable {Y : Type} [MeasurableSpace Y]

namespace Canonical
open Filter
open Real (exp exp_neg exp_pos)


variable (μ : Measure X) [IsFiniteMeasure μ] (ν : Measure Ω)
    (p : Ω → Stopped X) (m : Stopped.Joint p)

omit [MeasurableSpace Ω] in
theorem finite_path (n : ℕ) (z : Ω × VectorSample X) :
    (fixed μ).clock p n z = ((p z.1).cut n []).time (packets z.2) ∧
    (fixed μ).output p n z = ((p z.1).cut n []).delivered (packets z.2) := by
  obtain ⟨i,a,b⟩ := ((p z.1).finite_path _ ((fixed μ).increasing z.2) n).exists
  exact ⟨a.symm,b.symm⟩

include m

theorem duration_identity :
    (∫⁻ z, (fixed μ).hit p z ∂ν.prod (vectors μ)) = Stopped.expectedDuration μ ν p := by
  rw [Source.hit_eq]
  unfold Source.time
  rw [lintegral_iSup
    (fun n => ((fixed μ).measurable p m n).1.ennreal_ofReal)
    (fun _ _ h z => ENNReal.ofReal_le_ofReal ((fixed μ).clock_mono p z h)),
    (m.commute μ ν p).1]
  apply iSup_congr; intro n
  have a := ((fixed μ).measurable p m n).1.ennreal_ofReal
  rw [lintegral_prod _ a.aemeasurable]
  refine lintegral_congr fun ω => ?_
  simp only [fun y => (finite_path μ p n (ω,y)).1]
  let s := (p ω).cut n []
  have u : Integrable (fun y => s.time (packets y)) (vectors μ) := by
    have d := (((fixed μ).measurable p m n).1.comp
      (measurable_prodMk_left (β := VectorSample X) (x := ω)))
    simp only [Function.comp_def,fun y => (finite_path μ p n (ω,y)).1] at d
    exact Stopped.integral_of_cap _ d (fun _ => Script.time_nn _ _)
      (fun _ => (p ω).path_time n _)
  rw [← ofReal_integral_eq_lintegral_ofReal u (Eventually.of_forall
    fun _ => s.time_nn _),(law μ).elapsed]

theorem delivery_identity :
    (∫⁻ z, (fixed μ).atHit p z ∂ν.prod (vectors μ)) = Stopped.expectedDeliveries μ ν p := by
  rw [Source.atHit_eq]
  unfold Source.delivered
  rw [lintegral_iSup
    (fun n => ((fixed μ).measurable p m n).2.ennreal_ofReal)
    (fun _ _ h z => ENNReal.ofReal_le_ofReal ((fixed μ).output_mono p z h)),
    (m.commute μ ν p).2]
  apply iSup_congr; intro n
  have a := ((fixed μ).measurable p m n).2.ennreal_ofReal
  rw [lintegral_prod _ a.aemeasurable]
  refine lintegral_congr fun ω => ?_
  simp only [fun y => (finite_path μ p n (ω,y)).2]
  let s := (p ω).cut n []
  have u : Integrable (fun y => s.delivered (packets y)) (vectors μ) := by
    have d := (((fixed μ).measurable p m n).2.comp
      (measurable_prodMk_left (β := VectorSample X) (x := ω)))
    simp only [Function.comp_def,fun y => (finite_path μ p n (ω,y)).2] at d
    exact Stopped.integral_of_cap _ d (fun _ => Script.wins_nn _ _)
      (fun _ => (p ω).path_delivered n _)
  rw [← ofReal_integral_eq_lintegral_ofReal u (Eventually.of_forall
    fun _ => s.wins_nn _),(law μ).successes]

omit m in
theorem mixed_identity (q : Ω → Policy X) (a : JointQueries q) :
    (∫⁻ z, (fixed μ).hit (fun ω => (q ω).certify μ) z ∂ν.prod (vectors μ)) =
      mixedTime μ ν q :=
  (duration_identity μ ν _ (a.certify μ)).trans (certify_mixed μ ν q a)

#print axioms mixed_identity
#print axioms delivery_identity
end Canonical
end
end Aloha.Reference
