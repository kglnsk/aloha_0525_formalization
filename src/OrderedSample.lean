import PositionLaw
import LabelLaw
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-! Ordered samples and independent marks. No topology or countable
generator is required on the space of marks. -/
namespace Aloha.Poisson
open MeasureTheory Finset Real
open scoped Classical
noncomputable section

variable {X K U : Type} [MeasurableSpace X] [MeasurableSpace U]

/-- At fixed population size, the measure before division by the factorial.
It need not be a probability measure. -/
abbrev samples (μ : Measure X) (n : ℕ) := Measure.pi fun _ : Fin n => μ

namespace Partition
variable (P : Partition X K) (μ : Measure X) [IsFiniteMeasure μ]

def vector (n : ℕ) : Partition (Fin n → X) (Fin n → K) where
  tag x := fun i => P.tag (x i)
  fiber k := by
    have e : {x : Fin n → X | (fun i => P.tag (x i)) = k} =
        ⋂ i, {x : Fin n → X | P.tag (x i) = k i} := by
      ext; simp [funext_iff]
    rw [e]
    exact MeasurableSet.iInter fun i => (measurable_pi_apply (X := fun _ : Fin n => X) i) (P.fiber (k i))

theorem vector_weight (n : ℕ) (k : Fin n → K) :
    (P.vector n).w (samples μ n) k = iid (P.w μ) k := by
  have e : {x | (P.vector n).tag x = k} =
      Set.univ.pi fun i => {x | P.tag x = k i} := by
    ext x; simp [vector, Set.mem_pi, funext_iff]
  rw [w, Measure.real, e, samples, Measure.pi_pi, ENNReal.toReal_prod]
  rfl

variable [Fintype K]

theorem integrable_tag (f : K → ℝ) : Integrable (fun x => f (P.tag x)) μ := by
  let g := fun k => Set.indicator {x | P.tag x = k} (fun _ => f k)
  have e : (fun x => f (P.tag x)) = fun x => ∑ k, g k x := by
    funext x; simp [g, Set.indicator]
  rw [e]
  exact integrable_finsetSum _ fun k _ => (integrable_const _).indicator (P.fiber k)

/-- All functions of the finite labels are integrable at each level,
even if the observable is unbounded across levels. -/
theorem integrable_sample (n : ℕ) (f : Multiset K → ℝ) :
    Integrable (fun x : Fin n → X => f ((cloud univ x).map P.tag)) (samples μ n) := by
  simpa only [cloud, Multiset.map_map, vector, Function.comp_def] using
    (P.vector n).integrable_tag (samples μ n) (fun k => f (cloud univ k))

theorem sample_level (n : ℕ) (f : Multiset K → ℝ) :
    level μ n (fun x => f (x.map P.tag)) =
      (∫ x : Fin n → X, f ((cloud univ x).map P.tag) ∂samples μ n) / n.factorial := by
  rw [P.level_eq μ, ordered_vol]
  have h := (P.vector n).integrate (samples μ n) (fun k => f (cloud univ k))
  simp_rw [vector_weight] at h
  rw [← h]
  simp only [vector, cloud, Multiset.map_map, Function.comp_def]

end Partition

variable (μ : Measure X) [IsFiniteMeasure μ] (ρ : Measure U) [IsFiniteMeasure ρ]

/-- First draw positions, then one independent mark per packet, including
distinct occurrences which happen to have the same position. -/
def markLevel (n : ℕ) (g : Multiset (X × U) → ℝ) :=
  (∫ x : Fin n → X, ∫ u : Fin n → U, g (cloud univ fun i => (x i, u i))
      ∂samples ρ n ∂samples μ n) / n.factorial

theorem marked_level [Fintype K] (P : Partition (X × U) K)
    (n : ℕ) (f : Multiset K → ℝ) :
    level (μ.prod ρ) n (fun x => f (x.map P.tag)) =
      markLevel μ ρ n (fun x => f (x.map P.tag)) := by
  let g := fun x : Fin n → X × U => f ((cloud univ x).map P.tag)
  let e := MeasurableEquiv.arrowProdEquivProdArrow X U (Fin n)
  have he : MeasurePreserving e.symm ((samples μ n).prod (samples ρ n))
      (samples (μ.prod ρ) n) :=
    (measurePreserving_arrowProdEquivProdArrow X U (Fin n) (fun _ => μ) (fun _ => ρ)).symm
  have hi : Integrable (g ∘ e.symm) ((samples μ n).prod (samples ρ n)) :=
    he.integrable_comp_of_integrable (P.integrable_sample _ n f)
  rw [P.sample_level, ← he.integral_comp' g]
  have h := integral_prod (g ∘ e.symm) hi
  exact congrArg (· / (n.factorial : ℝ)) h

#print axioms marked_level
end
end Aloha.Poisson
