import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Rates

/-! The same exponential moments govern the variance
controlling the normalizer and the lower bound for the clock gain. -/
namespace Aloha.Moment
open Real MeasureTheory intervalIntegral
noncomputable section

def I (x T : ℝ) (k : ℕ) := ∫ u in (0:ℝ)..T, u^k * exp (x*u)
def weight (x : ℝ) (k : ℕ) (u : ℝ) := u^k*((1-u)*exp (x*u))
def W (x : ℝ) (k : ℕ) := ∫ u in (0:ℝ)..1, weight x k u

theorem expDer (x y : ℝ) : HasDerivAt (fun u => exp (x*u)) (x*exp (x*y)) y := by
  simpa [mul_comm] using ((hasDerivAt_id' y).const_mul x).exp

theorem mul_I0 (x T : ℝ) : x * I x T 0 = exp (x*T)-1 := by
  have b := integral_eq_sub_of_hasDerivAt (a:=0) (b:=T)
    (f:=fun u => exp (x*u)) (f':=fun u => x*exp (x*u))
    (fun u _ => expDer x u) (by apply Continuous.intervalIntegrable; fun_prop)
  simp only [intervalIntegral.integral_const_mul,mul_zero,exp_zero] at b
  simpa only [I,pow_zero,one_mul] using b

theorem mul_I (x T : ℝ) (n : ℕ) :
    x*I x T (n+1) = T^(n+1)*exp (x*T)-((n:ℝ)+1)*I x T n := by
  have b := integral_mul_deriv_eq_deriv_mul (a:=0) (b:=T)
    (u:=fun u => u^(n+1)) (v:=fun u => exp (x*u))
    (u':=fun u => (n+1:ℝ)*u^n) (v':=fun u => x*exp (x*u))
    (fun u _ => by simpa using hasDerivAt_pow (n+1) u)
    (fun u _ => expDer x u)
    (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop)
  simp only [zero_pow (Nat.succ_ne_zero n),zero_mul,sub_zero,
    show ∀ u : ℝ, u^(n+1)*(x*exp (x*u)) = x*(u^(n+1)*exp (x*u)) by intro; ring,
    mul_assoc ((n:ℝ)+1),intervalIntegral.integral_const_mul] at b
  exact b

theorem Wdiff (x : ℝ) (k : ℕ) : W x k = I x 1 k-I x 1 (k+1) := by
  unfold W weight I
  rw [← intervalIntegral.integral_sub
    (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  congr 1
  ext u
  ring

theorem integrable (x : ℝ) (k : ℕ) : IntervalIntegrable (weight x k) volume 0 1 := by
  apply Continuous.intervalIntegrable
  unfold weight
  fun_prop

theorem positiveSquare (x c : ℝ) : 0 ≤ W x 2 - 2*c*W x 1+c^2*W x 0 := by
  unfold W
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,← intervalIntegral.integral_sub
      (integrable x 2) ((integrable x 1).const_mul (2*c)),
    ← intervalIntegral.integral_add
      ((integrable x 2).sub ((integrable x 1).const_mul (2*c)))
      ((integrable x 0).const_mul (c^2))]
  apply intervalIntegral.integral_nonneg zero_le_one
  intro u h
  have hu := sub_nonneg.mpr h.2
  unfold weight
  linarith only [mul_nonneg (sq_nonneg (u-c)) (mul_nonneg hu (exp_pos (x*u)).le)]

theorem W21 (x : ℝ) : W x 2 ≤ W x 1 := by
  apply integral_mono_on zero_le_one (integrable x 2) (integrable x 1)
  intro u h
  have hu := sub_nonneg.mpr h.2
  unfold weight
  rw [pow_one]
  exact mul_le_mul_of_nonneg_right (pow_le_of_le_one h.1 h.2 (by decide)) (by positivity)

theorem moments (x : ℝ) :
    x^2*W x 0 = exp x-1-x ∧
    x^3*W x 1 = x*(exp x-1)-2*(exp x-1-x) ∧
    x^4*W x 2 = x^2*exp x-4*x*(exp x-1)+6*(exp x-1-x) := by
  have a := mul_I0 x 1
  have b := mul_I x 1 0
  have c := mul_I x 1 1
  have d := mul_I x 1 2
  norm_num at a b c d
  simp only [Wdiff]
  have k : x^2*I x 1 1 = x*exp x-(exp x-1) := by linarith [congrArg (x*·) b]
  have l : x^3*I x 1 2 = x^2*exp x-2*(x*exp x-(exp x-1)) := by
    linarith [congrArg (x^2*·) c]
  refine ⟨?_,?_,?_⟩
  · linarith [congrArg (x*·) a]
  · linarith [congrArg (x*·) k]
  · linarith [congrArg (x*·) l,congrArg (x^3*·) d]

theorem Wpos {x : ℝ} (xp : 0 < x) : 0 < W x 0 := by
  apply pos_of_mul_pos_right _ (sq_nonneg x)
  rw [(moments x).1]
  linarith [add_one_lt_exp xp.ne']

theorem variance {x : ℝ} (xp : 0 < x) :
    0 ≤ (W x 2 * W x 0 - (W x 1)^2) / (W x 0)^2 ∧
    (W x 2 * W x 0 - (W x 1)^2) / (W x 0)^2 ≤ 1/4 := by
  have wp := Wpos xp
  constructor
  · have s := positiveSquare x (W x 1/W x 0)
    field_simp at s
    exact div_nonneg (by linarith) (sq_nonneg _)
  · apply (div_le_iff₀ (by positivity)).mpr
    linarith [mul_le_mul_of_nonneg_right (W21 x) wp.le,sq_nonneg (W x 0-2*W x 1)]

#print axioms variance
end
end Aloha.Moment
