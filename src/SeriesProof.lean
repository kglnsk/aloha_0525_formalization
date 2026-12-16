import ScalarSums
import PricePanels

/-! The finite polynomials really majorize the two scores, including
the infinite Poisson series, the κ term, and the loss of the clock. -/
namespace Aloha.TestProof
open Aloha.Tests Bern.Expr Price Normal
noncomputable section

def full (g : Panel) (t : ℝ) := Scalar.budget (prof g t).a (prof g t)
variable {g : Panel} {t v : ℝ}

theorem gammaBounds (p : InPanel g t) (v : ℝ) (i : ℕ) :
    0 ≤ eval t v (gammaTerm g i) ∧
    eval t v (gammaTerm g i) ≤ Scalar.hn (prof g t).a (full g t) i / i.factorial := by
  have hp := p.cashBound
  have an := p.cash_nonneg
  simp only [gammaTerm,eval_div,eval_sub,Rat.cast_natCast,fact_eq,eval_h,Scalar.hn,full]
  split
  · exact ⟨div_nonneg (sub_nonneg.mpr (p.allotBound v)) (by positivity),
      div_le_div_of_nonneg_right (sub_le_sub hp (allotLower p v)) (by positivity)⟩
  · rw [eval_zero,sub_zero,sub_zero]
    exact ⟨div_nonneg an (by positivity),div_le_div_of_nonneg_right hp (by positivity)⟩

theorem freeLower (p : Chosen g t) (v : ℝ) :
    eval t v (freeSum g) ≤ ∑' k, Scalar.freeTerm (prof g t).a (full g t) k := by
  have s := Scalar.free_summable p.ap.le (truePrices p)
  apply le_trans _ (s.sum_le_tsum (Finset.range 17) (fun i _ =>
    Scalar.free_nn p.ap.le (truePrices p) i))
  rw [freeSum,eval_sum]
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨gn,ge⟩ := gammaBounds p.toInPanel v (i+2)
  obtain ⟨tn,te⟩ := tangentBounds p.toInPanel v (i+2)
  rw [eval_mul,Scalar.freeTerm,← div_mul_eq_mul_div]
  exact mul_le_mul ge te tn (gn.trans ge)

theorem essentialLower (p : Chosen g t) (v0 : 0 ≤ v) (v1 : v ≤ 1) :
    eval t v (mixedSum g) ≤ ∑' k, Scalar.essentialTerm (prof g t).a (full g t) v k := by
  have s := Scalar.essential_summable p.ap.le (truePrices p) v0 v1
  apply le_trans _ (s.sum_le_tsum (Finset.range 17) (fun i _ =>
    Scalar.essential_nn p.ap.le (truePrices p) v0 i))
  rw [mixedSum,eval_sum]
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨gn,ge⟩ := gammaBounds p.toInPanel v (i+2)
  obtain ⟨tn,te⟩ := tangentBounds p.toInPanel v (i+1)
  rw [eval_mul,eval_mul,eval_powers,Scalar.essentialTerm,← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right (mul_le_mul ge te tn (gn.trans ge)) (Scalar.geometric_nn v0 _)

theorem g0Bound (p : InPanel g t) (v : ℝ) :
    Scalar.g0 (prof g t).a (full g t) (prof g t) ≤ eval t v (Tests.p g) := by
  simp only [Tests.p,eval_sub,eval_mul,eval_num,Numeric.cast_alpha,Numeric.cast_omegaP,
    eval_length,eval_ell0,eval_clear t v g p.mem p.t0 p.t1,Scalar.g0,full]
  linarith only [p.cashBound]

theorem g1Bound (p : InPanel g t) (v : ℝ) :
    Scalar.g1 (prof g t).a (full g t) (prof g t) ≤ eval t v (Tests.q g) := by
  simp only [Tests.q,eval_sub,eval_mul,eval_num,Numeric.cast_alpha,Numeric.cast_omegaP,eval_add,
    eval_length,eval_ell1,eval_one,eval_clear t v g p.mem p.t0 p.t1,Scalar.g1,full]
  linarith only [p.cashBound,baseBound]

theorem lengthFee (p : InPanel g t) (v : ℝ) :
    eval t v (num (Numeric.delta/2)*
      (if right g ≤ Numeric.cap then (a g)^2 else num (Numeric.cap^2))) =
      Scalar.birth (prof g t).a/2 := by
  have z : Cut (ell g) (endR g) cap := by
    rw [← Numeric.cast_cap]
    exact p.cut (by decide +kernel)
  split
  · rename_i e
    have r : endR g ≤ cap := by rw [← Numeric.cast_cap]; exact Rat.cast_le.mpr e
    simp [Scalar.birth,min_eq_left (p.ar.trans r)]
    ring
  · rename_i e
    have r : ¬ endR g ≤ cap := by rw [← Numeric.cast_cap]; exact fun a => e (Rat.cast_le.mp a)
    simp [Scalar.birth,min_eq_right ((z.resolve_right r).trans p.la)]
    ring

theorem freePanel (p : Chosen g t) : Scalar.freeScore (prof g t).a (full g t) (prof g t) ≤ 0 := by
  have f := (parts p.mem p.t0 p.t1 le_rfl zero_le_one).2.1
  unfold OK free at f
  rw [eval_sub,eval_sub,lengthFee p.toInPanel] at f
  simp only [eval_add,eval_mul,eval_g0,eval_g1,eval_length] at f
  unfold Scalar.freeScore
  linarith only [f,g0Bound p.toInPanel 0,
    mul_le_mul_of_nonneg_left (g1Bound p.toInPanel 0) p.ap.le,freeLower p 0]

#print axioms freePanel
end
end Aloha.TestProof
