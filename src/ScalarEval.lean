import ScalarModel
import Gain
import PolynomialCertificate

/-! Interpretation of the polynomial language on the real scalar tests. -/
namespace Aloha.TestProof
open Aloha.Tests Bern Bern.Expr Normal Aloha.Matrix Price
noncomputable section

def prof (g : Panel) (t : ℝ) := point g.1 g.2 t
def cash (g : Panel) (t : ℝ) := available g.1 g.2 t
def ell (g : Panel) : ℝ := left g
def endR (g : Panel) : ℝ := right g

variable (t v : ℝ) (g : Panel)

@[simp] theorem eval_a : eval t v (field g Numeric.Node.a) = (prof g t).a := rfl
@[simp] theorem eval_ell0 : eval t v (field g Numeric.Node.ell0) = (prof g t).ell0 := rfl
@[simp] theorem eval_ell1 : eval t v (field g Numeric.Node.ell1) = (prof g t).ell1 := rfl
@[simp] theorem eval_g0 : eval t v (field g Numeric.Node.g0) = (prof g t).g0 := rfl
@[simp] theorem eval_g1 : eval t v (field g Numeric.Node.g1) = (prof g t).g1 := rfl
@[simp] theorem eval_G0 : eval t v (field g Numeric.Node.G0) = (prof g t).G0 := rfl
@[simp] theorem eval_G1 : eval t v (field g Numeric.Node.G1) = (prof g t).G1 := rfl
@[simp] theorem eval_d0 : eval t v (field g Numeric.Node.d0) = (prof g t).d0 := rfl
@[simp] theorem eval_d1 : eval t v (field g Numeric.Node.d1) = (prof g t).d1 := rfl
@[simp] theorem eval_C0 : eval t v (field g Numeric.Node.C0) = (prof g t).C0 := rfl
@[simp] theorem eval_C1 : eval t v (field g Numeric.Node.C1) = (prof g t).C1 := rfl
@[simp] theorem eval_ds : eval t v (field g Numeric.Node.ds) = (prof g t).ds := rfl
@[simp] theorem eval_sigma : eval t v (field g Numeric.Node.sigma) = (prof g t).sigma := rfl
@[simp] theorem eval_ad : eval t v (field g Numeric.Node.ad) = (prof g t).ad := rfl
@[simp] theorem eval_aG : eval t v (field g Numeric.Node.aG) = (prof g t).aG := rfl
@[simp] theorem eval_ac : eval t v (field g Numeric.Node.ac) = (prof g t).ac := rfl
@[simp] theorem eval_c : eval t v (field g Numeric.Node.c) = (prof g t).c := rfl
@[simp] theorem eval_ads : eval t v (field g Numeric.Node.ads) = (prof g t).ads := rfl
@[simp] theorem eval_bonus : eval t v (field g Numeric.Node.bonus) = (prof g t).bonus := rfl
@[simp] theorem eval_mix : eval t v (field g Numeric.Node.mix) = (prof g t).mix := rfl
@[simp] theorem eval_Gs : eval t v (field g Numeric.Node.Gs) = (prof g t).Gs := rfl
@[simp] theorem eval_gs : eval t v (field g Numeric.Node.gs) = (prof g t).gs := rfl

@[simp] theorem eval_length : eval t v (a g) = (prof g t).a := rfl
@[simp] theorem eval_h : eval t v (h g) = cash g t := rfl
@[simp] theorem eval_F0 : eval t v (F0 g) = Scalar.F0 (prof g t) := by
  simp [F0,Scalar.F0]
@[simp] theorem eval_F1 : eval t v (F1 g) = Scalar.F1 (prof g t) := by
  simp [F1,Scalar.F1]

theorem fact_eq (n : ℕ) : fact n = n.factorial := by
  induction n with
  | zero => rfl
  | succ k ih => rw [fact,Nat.factorial_succ,ih]

theorem eval_list (L : List Expr) :
    eval t v L.sum = (L.map (eval t v)).sum := by
  induction L with
  | nil => exact (eval_nat t v 0).trans (Nat.cast_zero)
  | cons u us ih => rw [List.sum_cons,List.map_cons,List.sum_cons,eval_add,ih]

theorem eval_sum (w : ℕ → Expr) (n : ℕ) :
    eval t v ((List.range n).map w).sum = ∑ i ∈ Finset.range n, eval t v (w i) := by
  rw [eval_list]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.map_append,List.sum_append,ih,
      List.map_singleton,List.map_singleton,List.sum_singleton,Finset.sum_range_succ]

theorem rat_sum (w : ℕ → ℚ) (n : ℕ) :
    (↑((List.range n).map w).sum:ℝ) = ∑ i ∈ Finset.range n, (w i:ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton,
      Rat.cast_add,ih,Finset.sum_range_succ]

theorem castCoeff (x T : ℚ) (n : ℕ) :
    (Tests.coefficient x T n:ℝ) =
    Normal.coefficient x T (ExpBox.upper (-(x*T))) n := by
  simp only [Tests.coefficient,Normal.coefficient,Rat.cast_div,Rat.cast_sub,Rat.cast_one,
    Rat.cast_mul,Rat.cast_pow,rat_sum,fact_eq,Rat.cast_natCast]

theorem eval_powers (n : ℕ) : eval t v (powers n) = Scalar.geometric v n := by
  simp only [powers,eval_sum,eval_pow,eval_ratio,Scalar.geometric]

theorem eval_gain :
    eval t v (Tests.gain g) =
      gainPoly (right g) (Numeric.duty (left g) (right g))
        (ExpBox.upper (-((15/10+right g)*Numeric.duty (left g) (right g))))
        (eval t v (c g)) 5 := by
  simp only [Tests.gain,eval_mul,eval_num,Numeric.bits,Rat.cast_div,Rat.cast_ofNat,gainPoly,
    eval_sum,eval_pow,eval_sub,castCoeff,Rat.cast_add]

theorem eval_clear (p : g ∈ Numeric.gaps) (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    eval t v (clear g) = cash g t + omegaP*payment (prof g t).a := by
  have E := paymentPanel (x:=g.1) (y:=g.2) p t0 t1
  simp only [clear,eval_add,eval_h,eval_mul,eval_num,Numeric.cast_omegaP,eval_affine,cast_tax]
  rw [prof,E]
  rfl

theorem eval_B : eval t v (B g) = upper (endR g) := by
  simp only [B,eval_num,Numeric.feeMax,Numeric.castIf,upper,Rat.cast_add,
    Numeric.cast_beta,Numeric.cast_mu,Numeric.cast_nu,Rat.cast_zero]
  have e : (Numeric.L2 < right g) ↔ L2 < endR g := by
    unfold endR
    rw [← Numeric.cast_L2,Rat.cast_lt]
  by_cases h : Numeric.L2 < right g
  · rw [if_pos h,if_pos (e.mp h)]
  · rw [if_neg h,if_neg (mt e.mpr h)]

end
end Aloha.TestProof
