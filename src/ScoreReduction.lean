import Clearance

/-! A precise sufficient statement over finite trees which contains
the remaining geometric and accounting work. An unresolved path may
have a liability bounded by a constant per slot. -/
namespace Aloha.Reference
open MeasureTheory Finset Poisson Real Filter Topology
noncomputable section

variable [Schedule]

def FiniteEstimate (C : ℝ) : Prop :=
  ∀ {K : Type} [Fintype K] (w : K → ℝ), 0 ≤ w →
    ∀ (t : Tree K) (n : ℕ), t.atMost n → t.legal w actualWeights (Word.empty K) →
    t.raw w (Word.empty K) ≤ Price.M*t.time w + C*(n*(1-t.p w actualWeights))

variable {C : ℝ} {X Ω : Type} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]

theorem FiniteEstimate.frontier (est : FiniteEstimate C) {A : ℝ} (F : Frontier A actualWeights)
    (n : ℕ) (u : F.tree.atMost n) : F.raw ≤ Price.M*F.time+C*(n*F.survival) := by
  let := F.finite
  exact est F.w F.wn _ n u F.legal

theorem FiniteEstimate.deterministic (est : FiniteEstimate C) (plan : Policy X)
    (endTime : Summable (plan.survival μ)) : 40*μ.real Set.univ ≤ 21*plan.mean μ := by
  have p := plan.integrable μ endTime
  have t := (residual (fun n => (plan.horizon μ n).survival_nn) p.decreases p.finite).const_mul C
  rw [mul_zero] at t
  exact plan.reduce μ endTime t (fun n => est.frontier _ n (plan.depth μ n))

/-- The seed and packets are independent. For a fixed seed the
packet expectation is taken with the same intensity measure μ.
The seed-averaged mean is the integral of the conditional means. -/
theorem FiniteEstimate.randomized [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] (est : FiniteEstimate C) (plan : Ω → Policy X)
    (endTime : ∀ᵐ s ∂ν, Summable ((plan s).survival μ))
    (p : Integrable (fun s => (plan s).mean μ) ν) :
    40*μ.real Set.univ ≤ 21*∫ s, (plan s).mean μ ∂ν := by
  have l := integral_mono_ae (integrable_const (40*μ.real Set.univ)) (p.const_mul 21)
    (endTime.mono fun s hs => est.deterministic μ (plan s) hs)
  rw [integral_const,integral_const_mul] at l
  simpa only [probReal_univ,one_smul] using l

#print axioms FiniteEstimate.randomized
end
end Aloha.Reference
