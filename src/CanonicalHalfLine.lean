import StripProcess
import OnlineAloha

/-! All real endpoints on the same explicit probability space.
Neither the rate theorem nor the stability theorem needs to assume
the existence of a half-line model. -/
namespace Aloha.Reference
open MeasureTheory Access Poisson Finset
open scoped ENNReal Classical
noncomputable section

variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω]
variable {Y : Type} [MeasurableSpace Y]

namespace Canonical
open Filter
open Real (exp exp_neg exp_pos)

variable {U : Type} [MeasurableSpace U] (ρ : Measure U) [IsProbabilityMeasure ρ]

omit [MeasurableSpace U] in
theorem no_overlap (a : ℝ) (i : ℕ) (h : a ≤ i) (y : VectorSample (ℝ × U)) :
    takeSet (window U a) (points i y) = 0 := by
  have e : strip U i ∩ window U a = ∅ := by
    exact Set.eq_empty_of_forall_notMem fun _ z => (not_lt.mpr (z.2.2.trans h)) z.1.1
  rw [points,take_take,e]
  simp [takeSet]

def before (a : ℝ) (y : space U) :=
  takeSet (window U a) (prefixAt ⌈a⌉₊ y)

omit [MeasurableSpace U] in
theorem before_eq (a : ℝ) (n : ℕ) (h : a ≤ n) (y : space U) :
    takeSet (window U a) (prefixAt n y) = before a y := by
  have t := Nat.ceil_le.mpr h
  induction n, t using Nat.le_induction with
  | base => rfl
  | succ k h' ih =>
    have u := no_overlap a k (Nat.ceil_le.mp h') (y k)
    rw [prefixAt,takeSet,Multiset.filter_add]
    change takeSet (window U a) (prefixAt k y) + takeSet (window U a) (points k (y k)) = _
    rw [u,add_zero,ih (Nat.ceil_le.mp h')]

omit [MeasurableSpace U] in
theorem nested {a b : ℝ} (h : a ≤ b) (y : space U) :
    takeSet (window U a) (before b y) = before a y := by
  have sub : window U a ⊆ window U b := Set.preimage_mono (Set.Icc_subset_Icc_right h)
  rw [before,take_take,Set.inter_eq_self_of_subset_right sub]
  exact before_eq a _ (h.trans (Nat.le_ceil b)) y

theorem before_law (a : ℝ) :
    PoissonSample ((intervalIntensity a).prod ρ) (stream ρ) (before a) := by
  have v := (prefix_law ρ ⌈a⌉₊).restrict
    (show MeasurableSet (window U a) from measurable_fst measurableSet_Icc)
  have e (b : ℝ) : (intervalIntensity b).prod ρ = (volume.prod ρ).restrict (window U b) :=
    (restrict_first ρ _).symm
  have sub : window U a ⊆ window U (⌈a⌉₊:ℝ) :=
    Set.preimage_mono (Set.Icc_subset_Icc_right (Nat.le_ceil a))
  rw [e,Measure.restrict_restrict_of_subset sub,← e] at v
  exact v

def halfLine : HalfLine ρ (stream ρ) where
  packets := before
  law := before_law ρ
  restrict := nested

theorem rate (ν : Measure Ω) [IsProbabilityMeasure ν] :
    (halfLine ρ).R ν ≤ 21 / 40 := (halfLine ρ).rate_bound ν

theorem online (ν : Measure Ω) [IsProbabilityMeasure ν] (g : Adaptive Ω ℝ)
    {r : ℝ} (h : 0 ≤ r) (s : (halfLine coins).smallInProbability ν (g.online r) r) :
    r ≤ 21/40 := g.stable r _ ν h s

#print axioms halfLine
#print axioms rate
#print axioms online
end Canonical
end
end Aloha.Reference
