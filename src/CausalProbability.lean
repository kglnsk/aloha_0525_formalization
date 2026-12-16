import CausalMean

/-! A bounded second moment of arrivals per slot turns convergence
of Q_t/t in probability into convergence of its first moment. -/
namespace Aloha.Reference
open MeasureTheory Access Poisson Finset
open scoped ENNReal Classical
noncomputable section

variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω]
variable {Y : Type} [MeasurableSpace Y]

open Filter Topology
variable {U : Type} [MeasurableSpace U] {ρ : Measure U} {π : Measure Y}
  [IsProbabilityMeasure ρ] [IsProbabilityMeasure π]

namespace HalfLine
variable (F : HalfLine ρ π) (ν : Measure Ω) [IsProbabilityMeasure ν]

variable {p : Ω → Stopped (ℝ × U)} {r : ℝ}

/-- The tail event is measured under the joint law of the channel
input and the public seed. -/
def rare (p : Ω → Stopped (ℝ × U)) (r ε : ℝ) (t : ℕ) :=
  {z | ε * t < F.backlog p r t z}

def smallInProbability (p : Ω → Stopped (ℝ × U)) (r : ℝ) :=
  ∀ ε : ℝ, 0 < ε →
    Tendsto (fun t => (ν.prod π).real (F.rare p r ε t)) atTop (𝓝 0)

omit [IsProbabilityMeasure π] in
theorem rare_measurable (m : Stopped.Joint p) (r ε : ℝ) (t : ℕ) :
    MeasurableSet (F.rare p r ε t) := by
  have a : Measurable (F.arrivals (Ω := Ω) r t) :=
    (measurable_of_countable (fun n : ℕ => (n:ℝ))).comp
      ((F.law (r*t)).observable.card.comp measurable_snd)
  exact measurableSet_lt measurable_const (a.sub (F.source.measurable p m t).2)

omit [IsProbabilityMeasure π] [MeasurableSpace Ω] in
theorem pointwise (hr : 0 ≤ r) (a : Causal p r)
    {t : ℕ} (ht : 0 < t) {ε c : ℝ} (e : 0 < ε) (k : 0 < c) (z : Ω × Y) :
    F.backlog p r t z / t ≤ ε + c / (t:ℝ)^2 * (F.arrivals r t z)^2 +
      (F.rare p r ε t).indicator (fun _ => 1/c) z := by
  have v : (0:ℝ) < t := by positivity
  by_cases q : z ∈ F.rare p r ε t
  · rw [Set.indicator_of_mem q]
    have h := div_le_div_of_nonneg_right (F.backlog_bounds hr a t z).2 v.le
    have j := abs_quadratic (F.arrivals r t z / t) 1 k
    rw [one_pow,div_pow] at j
    have u := le_abs_self (F.arrivals r t z / t)
    have b : 0 ≤ c / (t:ℝ)^2 * (F.arrivals r t z)^2 := by positivity
    have d : 0 ≤ 1/c := by positivity
    rw [show c * ((F.arrivals r t z)^2 / (t:ℝ)^2) =
      c / (t:ℝ)^2 * (F.arrivals r t z)^2 by ring] at j
    linarith only [e,u,b,d,h,j]
  rw [Set.indicator_of_notMem q,add_zero]
  have u := (div_le_iff₀ v).mpr (le_of_not_gt q)
  exact u.trans (le_add_of_nonneg_right (by positivity))

theorem uniform_tail (m : Stopped.Joint p) (hr : 0 ≤ r) (a : Causal p r)
    {t : ℕ} (ht : 0 < t) {ε c : ℝ} (e : 0 < ε) (k : 0 < c) :
    (∫ z, F.backlog p r t z ∂ν.prod π) / t ≤
      ε + c * (r^2+r) + (1/c) * (ν.prod π).real (F.rare p r ε t) := by
  have s := F.arrivals_second ν hr t
  have b := (F.backlog_integrable ν m hr t).div_const (t:ℝ)
  have f := s.1.const_mul (c/(t:ℝ)^2)
  have j := (integrable_const (μ := ν.prod π) (1/c)).indicator (F.rare_measurable m r ε t)
  have u := integral_mono b (((integrable_const ε).add f).add j)
    (F.pointwise hr a ht e k)
  rw [integral_div,integral_add' ((integrable_const ε).add f) j,
    integral_add' (integrable_const ε) f,integral_const_mul,integral_const,probReal_univ,one_smul,
    integral_indicator_const _ (F.rare_measurable m r ε t),smul_eq_mul,s.2] at u
  have d : (1:ℝ) ≤ t := by exact_mod_cast ht
  have w : c / (t:ℝ)^2 * ((r*t)^2 + r*t) ≤ c * (r^2+r) := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    have l := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right
      (by positivity : 0 ≤ (t:ℝ)) d) (mul_nonneg k.le hr)
    linarith only [l]
  linarith only [w,u]

theorem mean_of_probability (m : Stopped.Joint p) (hr : 0 ≤ r) (a : Causal p r)
    (h : F.smallInProbability ν p r) :
    Tendsto (fun t : ℕ => (∫ z, F.backlog p r t z ∂ν.prod π) / t) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    exact Eventually.of_forall fun t => hb.trans_le (div_nonneg
      (integral_nonneg (fun z => (F.backlog_bounds hr a t z).1)) (Nat.cast_nonneg _))
  intro b hb
  let c := (b/3) / (r^2+r+1)
  have k : 0 < c := by unfold c; positivity
  have u : c * (r^2+r+1) = b/3 := div_mul_cancel₀ _ (by positivity)
  have e : 0 < b/3 := by positivity
  have v := ((h (b/3) e).const_mul (1/c)).const_add (b/3 + c*(r^2+r))
  have g : b/3 + c*(r^2+r) + 1/c * 0 < b := by linarith only [k,u,hb]
  filter_upwards [eventually_gt_atTop 0,v.eventually_lt_const g] with t ht w
  exact (F.uniform_tail ν m hr a ht e k).trans_lt w

theorem stable_probability (m : Stopped.Joint p) (hr : 0 ≤ r) (a : Causal p r)
    (h : F.smallInProbability ν p r) : r ≤ 21/40 :=
  F.stable_mean ν m hr (F.mean_of_probability ν m hr a h)

#print axioms stable_probability
end HalfLine
end
end Aloha.Reference
