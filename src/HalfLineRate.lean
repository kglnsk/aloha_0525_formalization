import UnionClearance

/-! Unit-rate input on the positive half-line. The restriction
condition concerns the input alone. Strategies may inspect the
whole line from the first slot. -/
namespace Aloha.Reference
open MeasureTheory Access Poisson Finset
open scoped ENNReal Classical
noncomputable section

variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω]
variable {Y : Type} [MeasurableSpace Y]

variable {U : Type} [MeasurableSpace U]

def window (U : Type) (a : ℝ) : Set (ℝ × U) := Prod.fst ⁻¹' Set.Icc 0 a

/-- An unordered point process with independent packet marks.
For a negative endpoint the restriction has zero intensity. -/
structure HalfLine (ρ : Measure U) (π : Measure Y) where
  packets : ℝ → Y → Multiset (ℝ × U)
  law : ∀ a, PoissonSample ((intervalIntensity a).prod ρ) π (packets a)
  restrict : ∀ {a b : ℝ}, a ≤ b → ∀ y, takeSet (window U a) (packets b y) = packets a y

end
end Aloha.Reference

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

def source : Source (ℝ × U) π where
  intensity a := (intervalIntensity a).prod ρ
  finite _ := inferInstance
  sample := F.packets
  inc y := by
    intro a b h
    change F.packets a y ≤ F.packets b y
    rw [← F.restrict h]
    exact Multiset.filter_le _ _
  law := F.law

omit [IsProbabilityMeasure π] in
theorem mass (a : ℝ) : F.source.intensity a Set.univ = ENNReal.ofReal a :=
  (mark_mass (intervalIntensity a) ρ).trans (interval_mass a)

theorem stopped {p : Ω → Stopped (ℝ × U)} (m : Stopped.Joint p) :
    40 * F.source.meanDelivered p ν ≤ 21 * F.source.meanTime p ν :=
  F.source.stopped p ν m

theorem integrable_stop {p : Ω → Stopped (ℝ × U)} (m : Stopped.Joint p)
    (h : F.source.meanTime p ν ≠ ∞) :
    40 * (F.source.meanDelivered p ν).toReal ≤ 21 * (F.source.meanTime p ν).toReal :=
  F.source.integrable_stop p ν m h

def tau (q : Ω → Policy (ℝ × U)) (a : ℝ) := F.source.clearingTime ν q a

theorem clearing {q : Ω → Policy (ℝ × U)} (m : JointQueries q) (a : ℝ) :
    40 * ENNReal.ofReal a ≤ 21 * F.tau ν q a := by
  rw [← F.mass a]
  exact F.source.target_bound ν q m a

theorem rate {q : Ω → Policy (ℝ × U)} (m : JointQueries q) (a : ℝ) :
    ENNReal.ofReal a / F.tau ν q a ≤ 21/40 := by
  apply ENNReal.div_le_of_le_mul
  rw [← ENNReal.mul_div_right_comm,ENNReal.le_div_iff_mul_le (.inl (by norm_num)) (.inl (by finiteness)),
    mul_comm (ENNReal.ofReal a)]
  exact F.clearing ν m a

/-- Supremum over all jointly measurable public strategies on this
marked input. The public and private probability spaces are arbitrary. -/
def R := ⨆ q : {q : Ω → Policy (ℝ × U) // JointQueries q},
    limsup (fun a : ℝ => ENNReal.ofReal a / F.tau ν q.val a) atTop

theorem rate_bound : F.R ν ≤ 21/40 := by
  refine iSup_le fun q => ?_
  exact limsup_le_of_le (h := Eventually.of_forall (F.rate ν q.property))

theorem rate_decimal : (F.R ν).toReal ≤ (0.525 : ℝ) := by
  have t := ENNReal.toReal_mono (by finiteness) (F.rate_bound ν)
  norm_num [ENNReal.toReal_div] at t ⊢
  linarith

#print axioms integrable_stop
#print axioms rate_bound
end HalfLine
end
end Aloha.Reference
