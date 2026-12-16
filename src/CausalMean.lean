import CausalInput

/-! Throughput, offered load and loss accounting. No return to the
empty state is assumed. The count of undelivered packets includes
any permanently discarded packets. -/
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

theorem output_integrable (m : Stopped.Joint p) (t : ℕ) :
    Integrable (F.source.output p t) (ν.prod π) :=
  Stopped.integral_of_cap _ (F.source.measurable p m t).2
    (fun z => (F.source.bounds p t z).1) (fun z =>
      (F.source.bounds p t z).2.1.trans (F.source.bounds p t z).2.2)

theorem backlog_integrable (m : Stopped.Joint p) (hr : 0 ≤ r) (t : ℕ) :
    Integrable (F.backlog p r t) (ν.prod π) :=
  (F.arrivals_mean ν hr t).1.sub (F.output_integrable ν m t)

theorem delivered_by (m : Stopped.Joint p) (t : ℕ) :
    40 * (∫ z, F.source.output p t z ∂ν.prod π) ≤ 21*t := by
  have g := F.source.bounded_stop p ν m t
  have a (z : Ω × Y) := F.source.bounds p t z
  have h := Stopped.integral_of_cap (ν.prod π) (F.source.measurable p m t).1
    (fun z => (a z).1.trans (a z).2.1) (fun z => (a z).2.2)
  have e := integral_mono h (integrable_const (t:ℝ)) (fun z => (a z).2.2)
  rw [integral_const,probReal_univ,one_smul] at e
  linarith only [g,e]

/-- The expected number left undelivered grows at least linearly
when the offered load exceeds 21/40. -/
theorem shortfall (m : Stopped.Joint p) (hr : 0 ≤ r) (t : ℕ) :
    (r - 21/40) * t ≤ ∫ z, F.backlog p r t z ∂ν.prod π := by
  have a := F.arrivals_mean ν hr t
  rw [backlog_function,integral_sub a.1 (F.output_integrable ν m t),a.2]
  linarith only [F.delivered_by ν m t]
where
  backlog_function : F.backlog p r t =
      fun z => F.arrivals r t z - F.source.output p t z := rfl

theorem stable_mean (m : Stopped.Joint p) (hr : 0 ≤ r)
    (q : Tendsto (fun t : ℕ => (∫ z, F.backlog p r t z ∂ν.prod π) / t) atTop (𝓝 0)) :
    r ≤ 21/40 := by
  apply sub_nonpos.mp
  apply ge_of_tendsto q
  filter_upwards [eventually_gt_atTop 0] with t ht
  exact (le_div_iff₀ (by positivity : 0 < (t:ℝ))).mpr (F.shortfall ν m hr t)

/-- If losses leave the physical queue, it is the delivered rate
that is bounded. The assumption below is the accounting identity
N = D + B + L, with B the physical queue and L cumulative losses. -/
theorem loss_rate (m : Stopped.Joint p) (hr : 0 ≤ r)
    (B L : ℕ → Ω × Y → ℝ)
    (bi : ∀ t, Integrable (B t) (ν.prod π)) (li : ∀ t, Integrable (L t) (ν.prod π))
    (bal : ∀ t, ∀ᵐ z ∂ν.prod π, F.backlog p r t z = B t z + L t z)
    (sublinear : Tendsto (fun t : ℕ => (∫ z, B t z ∂ν.prod π) / t) atTop (𝓝 0))
    {loss : ℝ}
    (lost : Tendsto (fun t : ℕ => (∫ z, L t z ∂ν.prod π) / t) atTop (𝓝 loss)) :
    r - loss ≤ 21/40 := by
  have h := sublinear.add lost
  rw [zero_add] at h
  have e : r - 21/40 ≤ loss := by
    apply ge_of_tendsto h
    filter_upwards [eventually_gt_atTop 0] with t ht
    have a := F.shortfall ν m hr t
    rw [integral_congr_ae (bal t),integral_add (bi t) (li t)] at a
    rw [← add_div]
    exact (le_div_iff₀ (by positivity : 0 < (t:ℝ))).mpr a
  linarith only [e]

#print axioms stable_mean
#print axioms loss_rate
end HalfLine
end
end Aloha.Reference
