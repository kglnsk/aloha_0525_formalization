import SeedVolume

/-! Joint measurability of the queries suffices. For each fixed
horizon the tags are membership vectors indexed by finitely many
public words, independently of the seed. -/
namespace Aloha.Reference
open MeasureTheory Finset Poisson
open scoped Classical ENNReal
noncomputable section

variable {X Ω K : Type} [MeasurableSpace X] [MeasurableSpace Ω] [Fintype K]

def JointQueries (plan : Ω → Policy X) : Prop :=
  ∀ h, MeasurableSet {z : Ω × X | z.2 ∈ (plan z.1).query h}

namespace JointQueries
variable {plan : Ω → Policy X} (m : JointQueries plan)
include m

theorem fiber (n : ℕ) (k : Policy.tags n) :
    MeasurableSet {z : Ω × X | ((plan z.1).mask (words [] n)).tag z.2 = k} := by
  let I := words [] n
  have e : {z : Ω × X | ((plan z.1).mask I).tag z.2 = k} =
      ⋂ h : I, {z : Ω × X | decide (z.2 ∈ (plan z.1).query h) = k h} := by
    ext z
    simp [Policy.mask,funext_iff]
  rw [e]
  apply MeasurableSet.iInter
  intro h
  cases t : k h with
  | false =>
    convert (m h).compl using 1
    ext z
    simp
  | true =>
    convert m h using 1
    ext z
    simp

variable (μ : Measure X) [IsFiniteMeasure μ]

theorem weight (n : ℕ) (k : Policy.tags n) :
    Measurable (fun s => (plan s).W μ n k) :=
  (measurable_measure_prodMk_left (ν:=μ) (m.fiber n k)).ennreal_toReal

theorem survival (n : ℕ) : Measurable (fun s => (plan s).survival μ n) := by
  have a : ∀ s, (plan s).survival μ n =
      Real.exp (-size ((plan s).W μ n)) *
      U ((plan s).W μ n) ((plan s).openAt μ n n) := fun s => (plan s).at_open μ le_rfl
  simp only [a]
  refine (Program.size_measurable (m.weight μ n)).neg.exp.mul
    (Program.series_measurable (m.weight μ n) (fun x => ?_))
  exact measurable_const.sub (Program.done_measurable (m.weight μ n)
    (Policy.bit (words [] n)) n univ [] x)

theorem expected : Measurable (fun s => (plan s).expectedTime μ) :=
  Measurable.tsum (fun n => (m.survival μ n).ennreal_ofReal)

theorem survival_integrable (ν : Measure Ω) [IsProbabilityMeasure ν] (n : ℕ) :
    Integrable (fun s => (plan s).survival μ n) ν := by
  refine Integrable.of_bound (m.survival μ n).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun s => ?_)
  rw [Real.norm_of_nonneg ((plan s).survival_bounds μ n).1]
  exact ((plan s).survival_bounds μ n).2

#print axioms survival
#print axioms expected
end JointQueries
end
end Aloha.Reference
