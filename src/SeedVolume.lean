import ExtendedBound

/-! A finite tree has a measurable probability of noncompletion when
the intensities of the membership cells vary measurably with a seed.
The raw, unpruned rendering is used here. -/
namespace Aloha.Reference
open MeasureTheory Finset Poisson
open scoped Classical ENNReal
noncomputable section

variable {X Ω K : Type} [MeasurableSpace X] [MeasurableSpace Ω] [Fintype K]

namespace Program
variable {w : Ω → K → ℝ} (m : ∀ k, Measurable (fun s => w s k))
include m

theorem volume_measurable (i : ℕ) {f : Ω → Multiset K → ℝ}
    (b : ∀ x, Measurable (fun s => f s x)) : Measurable (fun s => vol (w s) i (f s)) := by
  induction i generalizing f with
  | zero => exact b 0
  | succ n ih =>
    simp only [vol]
    refine Measurable.div_const (Finset.measurable_fun_sum _ fun k _ => (m k).mul ?_) _
    exact ih (f:=fun s x => f s (k ::ₘ x)) (fun x => b _)

theorem series_measurable {f : Ω → Multiset K → ℝ}
    (b : ∀ x, Measurable (fun s => f s x)) : Measurable (fun s => U (w s) (f s)) :=
  Measurable.tsum (fun i => volume_measurable m i b)

theorem size_measurable : Measurable (fun s => size (w s)) :=
  Finset.measurable_fun_sum _ fun k _ => m k

theorem null_measurable (A : Finset K) :
    MeasurableSet {s | size (part (w s) A) = 0} := by
  simp only [part_size]
  exact measurableSet_eq_fun (Finset.measurable_fun_sum _ fun k _ => m k) measurable_const

theorem done_measurable (Q : History → Finset K) (n : ℕ) (A : Finset K)
    (h : History) (x : Multiset K) :
    Measurable (fun s => (build (w s) Q false n A h).finished x) := by
  induction n generalizing A h with
  | zero =>
    simp only [build,Tree.finished,apply_ite (fun T => Tree.evalPath 0 1 T x)]
    exact Measurable.ite (null_measurable m A) measurable_const measurable_const
  | succ n ih =>
    simp only [build, Bool.false_eq_true,false_and,if_false,Tree.finished,
      apply_ite (fun T => Tree.evalPath 0 1 T x),Tree.evalPath,zero_add,byCount]
    refine Measurable.ite (null_measurable m A) measurable_const ?_
    split_ifs <;> exact ih _ _

#print axioms done_measurable
end Program
end
end Aloha.Reference
