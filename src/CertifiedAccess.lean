import PublicClock
import CanonicalHalfLine

/-! First-stop delivery bounds, finite and infinite realizations,
and supremum over public and private probability spaces. -/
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


def hit (z : Ω × Y) := (p z.1).first (F.input z.2)

def atHit (z : Ω × Y) : ℝ≥0∞ :=
  if e : ∃ n, (p z.1).stops (F.input z.2) n then
    ENNReal.ofReal ((Stopped.continuous (p z.1).plan).winsAt (F.input z.2) (Nat.find e))
  else ⨆ n, ENNReal.ofReal ((Stopped.continuous (p z.1).plan).winsAt (F.input z.2) n)

omit [MeasurableSpace Ω] in
theorem hit_eq : F.hit p = F.time p := by
  funext z
  exact ((p z.1).duration_eq_first (F.input z.2)).symm

omit [MeasurableSpace Ω] in
theorem atHit_eq : F.atHit p = F.delivered p := by
  funext z
  unfold atHit
  split
  · rename_i e; exact ((p z.1).delivered_eq_first _ (F.increasing z.2) e).symm
  rename_i e
  apply iSup_congr; intro n
  unfold output Stopped.winsAt
  rw [(p z.1).never_run _ e]

theorem measurable_hit (m : Stopped.Joint p) :
    Measurable (F.hit p) ∧ Measurable (F.atHit p) := by
  rw [F.hit_eq,F.atHit_eq]
  exact ⟨F.measurable_time p m,F.measurable_delivered p m⟩

theorem hits_ae (m : Stopped.Joint p) (h : (∫⁻ z, F.hit p z ∂ν.prod π) ≠ ∞) :
    ∀ᵐ z ∂ν.prod π, ∃ n, (p z.1).stops (F.input z.2) n := by
  filter_upwards [ae_lt_top (F.measurable_hit p m).1 h] with z hz
  by_contra v
  rw [hit,Stopped.first,dif_neg v] at hz
  exact lt_irrefl _ hz

variable [IsProbabilityMeasure π] [IsProbabilityMeasure ν]

theorem stopped_exact (m : Stopped.Joint p) :
    40 * (∫⁻ z, F.atHit p z ∂ν.prod π) ≤ 21 * (∫⁻ z, F.hit p z ∂ν.prod π) := by
  rw [F.hit_eq,F.atHit_eq]
  exact F.stopped p ν m

theorem integrable_exact (m : Stopped.Joint p) (h : (∫⁻ z, F.hit p z ∂ν.prod π) ≠ ∞) :
    40 * (∫⁻ z, F.atHit p z ∂ν.prod π).toReal ≤
      21 * (∫⁻ z, F.hit p z ∂ν.prod π).toReal := by
  rw [F.hit_eq] at h
  rw [F.hit_eq,F.atHit_eq]
  exact F.integrable_stop p ν m h

#print axioms stopped_exact
end Source
end
end Aloha.Reference

namespace Aloha.Reference
open MeasureTheory Access Poisson Finset
open scoped ENNReal Classical
noncomputable section

variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω]
variable {Y : Type} [MeasurableSpace Y]

namespace Canonical
open Filter
open Real (exp exp_neg exp_pos)


variable (μ : Measure X) [IsFiniteMeasure μ]

def fixed : Source X (vectors μ) where
  intensity _ := μ
  finite _ := inferInstance
  sample _ := packets
  inc _ := monotone_const
  law _ := law μ

theorem finite_stopping (ν : Measure Ω) [IsProbabilityMeasure ν] (p : Ω → Stopped X)
    (m : Stopped.Joint p) :
    40 * (∫⁻ z, (fixed μ).atHit p z ∂ν.prod (vectors μ)) ≤
      21 * (∫⁻ z, (fixed μ).hit p z ∂ν.prod (vectors μ)) :=
  (fixed μ).stopped_exact p ν m

theorem line_stopping {U : Type} [MeasurableSpace U] (ρ : Measure U) [IsProbabilityMeasure ρ]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (p : Ω → Stopped (ℝ × U)) (m : Stopped.Joint p) :
    40 * (∫⁻ z, (halfLine ρ).source.atHit p z ∂ν.prod (stream ρ)) ≤
      21 * (∫⁻ z, (halfLine ρ).source.hit p z ∂ν.prod (stream ρ)) :=
  (halfLine ρ).source.stopped_exact p ν m

/-- Both independent sources of randomness can be chosen by the protocol. -/
def fullRate : ℝ≥0∞ :=
  ⨆ (U : Type) (_ : MeasurableSpace U) (ρ : Measure U) (_ : IsProbabilityMeasure ρ)
    (W : Type) (_ : MeasurableSpace W) (ν : Measure W) (_ : IsProbabilityMeasure ν),
    (halfLine ρ).R ν

theorem full_rate : fullRate ≤ 21/40 := by
  unfold fullRate
  refine iSup_le fun U => iSup_le fun u => iSup_le fun ρ => iSup_le fun p =>
    iSup_le fun W => iSup_le fun w => iSup_le fun ν => iSup_le fun q => ?_
  exact rate ρ ν

#print axioms finite_stopping
#print axioms line_stopping
#print axioms full_rate
end Canonical
end
end Aloha.Reference
