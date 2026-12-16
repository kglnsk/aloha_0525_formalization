import InfiniteScript
import SampleCount

/-! A union of consistent increasing finite Poisson samples. Intensity
may be infinite on an individual query. Independent public randomness
is represented by a product of the seed law and the input law. -/
namespace Aloha.Reference
open MeasureTheory Access Poisson Finset
open scoped ENNReal Classical
noncomputable section

variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω]
variable {Y : Type} [MeasurableSpace Y]

structure Source (X : Type) [MeasurableSpace X] (π : Measure Y) where
  intensity : ℝ → Measure X
  finite : ∀ a, IsFiniteMeasure (intensity a)
  sample : ℝ → Y → Multiset X
  inc : ∀ y, Monotone (fun a => sample a y)
  law : ∀ a, PoissonSample (intensity a) π (sample a)

attribute [instance] Source.finite
end
end Aloha.Reference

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

def input (y : Y) (i : ℕ) := F.sample i y

theorem increasing (y : Y) : Monotone (F.input y) :=
  fun _ _ h => F.inc y (Nat.cast_le.mpr h)

def clock (n : ℕ) (z : Ω × Y) := (p z.1).timeAt (F.input z.2) n
def output (n : ℕ) (z : Ω × Y) := (p z.1).winsAt (F.input z.2) n

omit [MeasurableSpace Ω] in
theorem clock_limit (n : ℕ) (z : Ω × Y) :
    Tendsto (fun i : ℕ => ((p z.1).cut n []).time (F.input z.2 i)) atTop
      (𝓝 (F.clock p n z)) :=
  tendsto_const_nhds.congr' (((p z.1).finite_path _ (F.increasing z.2) n).mono
    fun _ e => e.1.symm)

omit [MeasurableSpace Ω] in
theorem output_limit (n : ℕ) (z : Ω × Y) :
    Tendsto (fun i : ℕ => ((p z.1).cut n []).delivered (F.input z.2 i)) atTop
      (𝓝 (F.output p n z)) :=
  tendsto_const_nhds.congr' (((p z.1).finite_path _ (F.increasing z.2) n).mono
    fun _ e => e.2.symm)

theorem measurable (m : Stopped.Joint p) (n : ℕ) :
    Measurable (F.clock p n) ∧ Measurable (F.output p n) := by
  have a (i : ℕ) := m.product (F.law i).observable n
  exact ⟨measurable_of_tendsto_metrizable (fun i => (a i).1)
      (tendsto_pi_nhds.mpr (F.clock_limit p n)),
    measurable_of_tendsto_metrizable (fun i => (a i).2)
      (tendsto_pi_nhds.mpr (F.output_limit p n))⟩

omit [MeasurableSpace Ω] in
theorem clock_mono (z : Ω × Y) : Monotone (fun i => F.clock p i z) :=
  ((p z.1).path_mono _ (F.increasing z.2)).1

omit [MeasurableSpace Ω] in
theorem output_mono (z : Ω × Y) : Monotone (fun i => F.output p i z) :=
  ((p z.1).path_mono _ (F.increasing z.2)).2

omit [MeasurableSpace Ω] in
theorem bounds (n : ℕ) (z : Ω × Y) :
    0 ≤ F.output p n z ∧ F.output p n z ≤ F.clock p n z ∧ F.clock p n z ≤ n :=
  (p z.1).path_bounds _ (F.increasing z.2) n

/-- Pathwise totals. In particular a run that never stops has
unbounded clock, even when it makes finitely many deliveries. -/
def time (z : Ω × Y) := ⨆ n, ENNReal.ofReal (F.clock p n z)
def delivered (z : Ω × Y) := ⨆ n, ENNReal.ofReal (F.output p n z)

def meanTime := ∫⁻ z, F.time p z ∂ν.prod π
def meanDelivered := ∫⁻ z, F.delivered p z ∂ν.prod π

theorem measurable_time (m : Stopped.Joint p) : Measurable (F.time p) :=
  Measurable.iSup fun n => (F.measurable p m n).1.ennreal_ofReal

theorem measurable_delivered (m : Stopped.Joint p) : Measurable (F.delivered p) :=
  Measurable.iSup fun n => (F.measurable p m n).2.ennreal_ofReal

variable [IsProbabilityMeasure π] [IsProbabilityMeasure ν]

theorem bounded_stop (m : Stopped.Joint p) (n : ℕ) :
    40 * (∫ z, F.output p n z ∂ν.prod π) ≤ 21 * (∫ z, F.clock p n z ∂ν.prod π) := by
  have a (i : ℕ) := m.product (F.law i).observable n
  have dt : Tendsto (fun i : ℕ =>
      ∫ z : Ω × Y, ((p z.1).cut n []).time (F.input z.2 i) ∂ν.prod π) atTop
      (𝓝 (∫ z, F.clock p n z ∂ν.prod π)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (n:ℝ))
      (fun i => (a i).1.aestronglyMeasurable) (integrable_const _) ?_
      (Eventually.of_forall (F.clock_limit p n))
    exact fun i => Eventually.of_forall fun z => by
      rw [Real.norm_of_nonneg (Script.time_nn _ _)]
      exact (p z.1).path_time n _
  have dd : Tendsto (fun i : ℕ =>
      ∫ z : Ω × Y, ((p z.1).cut n []).delivered (F.input z.2 i) ∂ν.prod π) atTop
      (𝓝 (∫ z, F.output p n z ∂ν.prod π)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (n:ℝ))
      (fun i => (a i).2.aestronglyMeasurable) (integrable_const _) ?_
      (Eventually.of_forall (F.output_limit p n))
    exact fun i => Eventually.of_forall fun z => by
      rw [Real.norm_of_nonneg (Script.wins_nn _ _)]
      exact (p z.1).path_delivered n _
  exact le_of_tendsto_of_tendsto (dd.const_mul 40) (dt.const_mul 21)
    (Eventually.of_forall fun i => (F.law i).randomized ν m n)

theorem stopped (m : Stopped.Joint p) :
    40 * F.meanDelivered p ν ≤ 21 * F.meanTime p ν := by
  have md (n : ℕ) := (F.measurable p m n).2
  have mt (n : ℕ) := (F.measurable p m n).1
  have a : F.meanTime p ν =
      ⨆ n, ∫⁻ z, ENNReal.ofReal (F.clock p n z) ∂ν.prod π :=
    lintegral_iSup (fun n => (mt n).ennreal_ofReal) fun _ _ h z =>
      ENNReal.ofReal_le_ofReal (F.clock_mono p z h)
  have b : F.meanDelivered p ν =
      ⨆ n, ∫⁻ z, ENNReal.ofReal (F.output p n z) ∂ν.prod π :=
    lintegral_iSup (fun n => (md n).ennreal_ofReal) fun _ _ h z =>
      ENNReal.ofReal_le_ofReal (F.output_mono p z h)
  rw [b,a,ENNReal.mul_iSup,ENNReal.mul_iSup]
  refine iSup_mono fun n => ?_
  have dn (z : Ω × Y) := (F.bounds p n z).1
  have tn (z : Ω × Y) := (dn z).trans (F.bounds p n z).2.1
  have d := Stopped.integral_of_cap (ν.prod π) (md n) dn
    (fun z => (F.bounds p n z).2.1.trans (F.bounds p n z).2.2)
  have t := Stopped.integral_of_cap (ν.prod π) (mt n) tn (fun z => (F.bounds p n z).2.2)
  rw [← ofReal_integral_eq_lintegral_ofReal d (Eventually.of_forall dn),
    ← ofReal_integral_eq_lintegral_ofReal t (Eventually.of_forall tn)]
  simpa only [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 40),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 21),ENNReal.ofReal_ofNat] using
    ENNReal.ofReal_le_ofReal (F.bounded_stop p ν m n)

theorem integrable_stop (m : Stopped.Joint p) (h : F.meanTime p ν ≠ ∞) :
    40 * (F.meanDelivered p ν).toReal ≤ 21 * (F.meanTime p ν).toReal := by
  have b := ENNReal.toReal_mono (by finiteness) (F.stopped p ν m)
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofNat] using b

#print axioms stopped
end Source
end
end Aloha.Reference
