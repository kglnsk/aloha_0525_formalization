import CertifiedStop

/-! Any target finite window may be certified using the entire
union as query domain. The mean may be infinite. -/
namespace Aloha.Reference
open MeasureTheory Access Poisson Finset
open scoped ENNReal Classical
noncomputable section

variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω]
variable {Y : Type} [MeasurableSpace Y]

open Filter Topology

variable {π : Measure Y}
namespace Source
variable (F : Source X π) (p : Ω → Stopped X) (ν : Measure Ω)

variable (q : Ω → Policy X)

def view (a : ℝ) (ω : Ω) := (q ω).certify (F.intensity a)
def clearingTime (a : ℝ) := F.meanTime (F.view q a) ν

omit [MeasurableSpace Ω] in
theorem target_path (a : ℝ) (ω : Ω) (y : Y)
    (u : ∀ h, F.intensity a ((q ω).uncovered h) = 0 →
      takeSet ((q ω).uncovered h) (F.sample a y) = 0)
    (t : F.time (F.view q a) (ω,y) ≠ ∞) :
    ((F.sample a y).card : ℝ≥0∞) ≤ F.delivered (F.view q a) (ω,y) := by
  obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt t
  let s := (F.view q a ω).cut n []
  have ev : ∀ᶠ i : ℕ in atTop, a ≤ (i:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop a)
  obtain ⟨i,hi,tx,dx⟩ := (ev.and ((F.view q a ω).finite_path _ (F.increasing y) n)).exists
  have v : ENNReal.ofReal (F.clock (F.view q a) n (ω,y)) < n :=
    lt_of_le_of_lt (le_iSup (fun j => ENNReal.ofReal (F.clock (F.view q a) j (ω,y))) n) hn
  change ENNReal.ofReal ((F.view q a ω).timeAt (F.input y) n) < n at v
  rw [← tx,Script.time,ENNReal.ofReal_natCast] at v
  have h : (s.run (F.input y i)).slots < n := Nat.cast_lt.mp v
  have d := (q ω).covered (F.intensity a) n (F.inc y hi) u h
  refine le_iSup_of_le n ?_
  change _ ≤ ENNReal.ofReal ((F.view q a ω).winsAt (F.input y) n)
  rw [← dx,Script.delivered,ENNReal.ofReal_natCast]
  exact Nat.cast_le.mpr d

variable [IsProbabilityMeasure π] [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure ν] in
theorem target_ae (m : JointQueries q) (a : ℝ) (t : F.clearingTime ν q a ≠ ∞) :
    ∀ᵐ z ∂ν.prod π, ((F.sample a z.2).card : ℝ≥0∞) ≤ F.delivered (F.view q a) z := by
  have mt := F.measurable_time (F.view q a) (m.certify _)
  have md := F.measurable_delivered (F.view q a) (m.certify _)
  have mc : Measurable (fun z : Ω × Y => ((F.sample a z.2).card : ℝ≥0∞)) :=
    (measurable_of_countable (fun n : ℕ => (n:ℝ≥0∞))).comp
      ((F.law a).observable.card.comp measurable_snd)
  have p := ae_lt_top mt t
  rw [Measure.ae_prod_iff_ae_ae (measurableSet_lt mt measurable_const)] at p
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_le mc md)).mpr
  filter_upwards [p] with ω ho
  filter_upwards [ho,(F.law a).avoids (q ω)] with y hy u
  exact F.target_path q a ω y u hy.ne

theorem counted (a : ℝ) :
    (∫⁻ z : Ω × Y, ((F.sample a z.2).card : ℝ≥0∞) ∂ν.prod π) = F.intensity a Set.univ := by
  have m : Measurable (fun z : Ω × Y => ((F.sample a z.2).card : ℝ≥0∞)) :=
    (measurable_of_countable (fun n : ℕ => (n:ℝ≥0∞))).comp
      ((F.law a).observable.card.comp measurable_snd)
  have t := (F.law a).first
  have e := ofReal_integral_eq_lintegral_ofReal t.1
    (Eventually.of_forall fun _ => Nat.cast_nonneg _)
  rw [t.2,Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)] at e
  simp only [ENNReal.ofReal_natCast] at e
  rw [lintegral_prod _ m.aemeasurable]
  simp only [← e,lintegral_const,measure_univ,mul_one]

theorem target_bound (m : JointQueries q) (a : ℝ) :
    40 * F.intensity a Set.univ ≤ 21 * F.clearingTime ν q a := by
  by_cases t : F.clearingTime ν q a = ∞
  · rw [t,ENNReal.mul_top (by norm_num)]; exact le_top
  rw [← F.counted ν a]
  have k := lintegral_mono_ae (F.target_ae ν q m a t)
  exact (mul_le_mul_right k 40).trans (F.stopped (F.view q a) ν (m.certify _))

#print axioms target_bound
end Source
end
end Aloha.Reference
