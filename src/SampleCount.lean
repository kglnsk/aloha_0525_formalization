import PacketSample

/-! Derivation of the ordinary Poisson count, its two moments and
the absence of points in null sets directly from the partition law. -/
namespace Aloha.Reference
open MeasureTheory Access Poisson Finset
open scoped ENNReal Classical
noncomputable section

variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω]
variable {Y : Type} [MeasurableSpace Y]

open Filter
open Real (exp exp_neg exp_pos)

namespace PoissonSample
variable {μ : Measure X} [IsFiniteMeasure μ] {π : Measure Y} [IsProbabilityMeasure π]
  {x : Y → Multiset X} (l : PoissonSample μ π x)
include l

omit [IsProbabilityMeasure π] in
theorem count_mass (n : ℕ) :
    π.real {y | (x y).card = n} = exp (-μ.real Set.univ) * coeff (μ.real Set.univ) n := by
  let P : Poisson.Partition X Unit := ⟨fun _ => (),fun _ => by simp⟩
  let f := ind (fun z : Multiset Unit => z.card = n)
  have e : (fun y => f ((x y).map P.tag)) =
      Set.indicator {y | (x y).card = n} (fun _ => (1:ℝ)) := by
    funext; simp [f,ind,Set.indicator]
  have h := l.law P f (Bdd.indicator _)
  rw [e,integral_indicator_const 1 (measurableSet_eq_fun l.observable.card measurable_const),
    smul_eq_mul,mul_one,avg,U] at h
  have v (i : ℕ) : vol (P.w μ) i f =
      (if i = n then 1 else 0) * coeff (μ.real Set.univ) i := by
    rw [← P.mass μ]
    rw [show f = fun z : Multiset Unit => if z.card = n then 1 else 0 by
      funext z; unfold f ind; split_ifs <;> rfl]
    exact fixed_count (P.nn μ) (fun k => if k = n then 1 else 0) i
  simp only [v,P.mass μ,ite_mul,one_mul,zero_mul] at h
  rw [tsum_eq_single n (fun i ne => if_neg ne),if_pos rfl] at h
  exact h

theorem moment (g : ℕ → ℝ) (gn : ∀ i, 0 ≤ g i) {b : ℝ} (bn : 0 ≤ b)
    (s : HasSum (fun n => g n * coeff (μ.real Set.univ) n) (b * exp (μ.real Set.univ))) :
    Integrable (fun y => g (x y).card) π ∧ (∫ y, g (x y).card ∂π) = b := by
  let E := fun n => {y | (x y).card = n}
  have me (n : ℕ) : MeasurableSet (E n) :=
    measurableSet_eq_fun l.observable.card measurable_const
  have t : HasSum (fun n => g n * π.real (E n)) b := by
    have d := s.mul_left (exp (-μ.real Set.univ))
    rw [exp_neg,mul_left_comm _ b,inv_mul_cancel₀ (exp_pos _).ne',mul_one,← exp_neg] at d
    unfold E
    simp_rw [l.count_mass,mul_left_comm (g _) (exp _)]
    exact d
  have z : (fun y => ENNReal.ofReal (g (x y).card)) =
      fun y => ∑' n, (E n).indicator (fun _ => ENNReal.ofReal (g n)) y := by
    funext y
    simp [E, Set.indicator]
  have u : (∫⁻ y, ENNReal.ofReal (g (x y).card) ∂π) = ENNReal.ofReal b := by
    rw [z,lintegral_tsum (fun n => (measurable_const.indicator (me n)).aemeasurable),
      ← t.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
        (fun n => mul_nonneg (gn n) measureReal_nonneg) t.summable]
    apply tsum_congr; intro n
    rw [lintegral_indicator_const (me n),ENNReal.ofReal_mul (gn n),Measure.real,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have m := ((measurable_of_countable g).comp l.observable.card).aestronglyMeasurable (μ := π)
  have h : 0 ≤ᵐ[π] fun y => g (x y).card := Eventually.of_forall fun _ => gn _
  refine ⟨⟨m,(hasFiniteIntegral_iff_ofReal h).mpr (by rw [u]; finiteness)⟩,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae h m,u,ENNReal.toReal_ofReal bn]

theorem first : Integrable (fun y => ((x y).card:ℝ)) π ∧
    (∫ y, ((x y).card:ℝ) ∂π) = μ.real Set.univ :=
  l.moment (fun n => n) (fun _ => Nat.cast_nonneg _) measureReal_nonneg (mean_series _)

theorem second : Integrable (fun y => ((x y).card:ℝ)^2) π ∧
    (∫ y, ((x y).card:ℝ)^2 ∂π) = (μ.real Set.univ)^2 + μ.real Set.univ :=
  l.moment (fun n => (n:ℝ)^2) (fun _ => sq_nonneg _)
    (add_nonneg (sq_nonneg _) measureReal_nonneg) (second_series _)

omit [IsFiniteMeasure μ] in
theorem null_empty {S : Set X} (m : MeasurableSet S) (p : μ S = 0) :
    ∀ᵐ y ∂π, takeSet S (x y) = 0 := by
  let P : Poisson.Partition X Bool := ⟨fun i => decide (i ∈ S),fun k => by
    cases k
    · convert m.compl using 1; ext; simp
    · convert m using 1; ext; simp⟩
  have e : P.w μ true = 0 := by simp [Poisson.Partition.w,P,Measure.real,p]
  let f := ind (fun z : Multiset Bool => true ∈ z)
  have h := l.law P f (Bdd.indicator _)
  have u : avg (P.w μ) f = 0 := by
    have r : U (P.w μ) f = U (P.w μ) (fun _ => 0) :=
      U_congr (P.nn μ) (fun z v => if_neg (fun m => v true m e))
    rw [avg,r,U_const,zero_mul,mul_zero]
  let T := {y | (takeSet S (x y)).card ≠ 0}
  have mt : MeasurableSet T := (measurableSet_eq_fun (l.observable S m) measurable_const).compl
  have a : (fun y => f ((x y).map P.tag)) = T.indicator (fun _ => (1:ℝ)) := by
    funext y
    simp [T,takeSet,Multiset.card_eq_zero,Multiset.filter_eq_nil,
      P,f,ind,Set.indicator,Multiset.mem_map]
  rw [u,a,integral_indicator_const 1 mt,smul_eq_mul,mul_one] at h
  simp only [← Multiset.card_eq_zero,ae_iff]
  exact (measureReal_eq_zero_iff (measure_ne_top π T)).mp h

#print axioms first
#print axioms second
#print axioms null_empty
end PoissonSample
end
end Aloha.Reference
