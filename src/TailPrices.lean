import TailProfiles
namespace Aloha.Tail
open Price Pricing Scalar
noncomputable section

theorem poly_one {a : ℝ} (an : 0 ≤ a) : 1 ≤ Volume.polynomial a := by
  unfold Volume.polynomial
  linarith [sq_nonneg a,show 0 ≤ a^3 by positivity]

theorem bigExp {a s : ℝ} (al : 7 ≤ a) (sn : 0 ≤ s) (sa : s ≤ a) :
    F0 bigRow+(a-s)*upper a/3+s*F1p bigRow ≤ bigH*Real.exp ((a+2*s)/3) := by
  have H := positiveBig
  have one : 0 < 1+a/3 := by linarith
  have m := mul_le_mul (Real.add_one_le_exp (a/3)) (Real.add_one_le_exp (2*s/3))
    (by linarith) (Real.exp_pos _).le
  rw [← Real.exp_add,show a/3+2*s/3=(a+2*s)/3 by ring] at m
  have u := mul_le_mul_of_nonneg_left (upperLimit a) (sub_nonneg.mpr sa)
  apply le_trans _ (mul_le_mul_of_nonneg_left m H.le)
  have term := mul_nonneg sn (by linarith : 0 ≤ a-7)
  norm_num [F0,F1p,bigH,M,omegaP,beta,mu,nu,phi,J,xi,delta,cfree,cold] at u ⊢
  linarith

theorem smallExp {a s : ℝ} (_sn : 0 ≤ s) (sa : s ≤ a) :
    F0 smallRow+(a-s)*upper a/3+s*F1p smallRow ≤ M*Real.exp ((a+2*s)/3) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) positiveM.le)
  have u := mul_le_mul_of_nonneg_left (upperLimit a) (sub_nonneg.mpr sa)
  norm_num [F0,F1p,M,beta,mu,nu,phi,J,xi,delta] at u ⊢
  linarith

theorem smallPrices {a : ℝ} (an : 0 ≤ a) (au : a ≤ 1/20000) : Prices a M smallRow := by
  have u := upperLimit a
  have m := le_min an zero_le_one
  refine ⟨smallOK,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,fun _ => smallExp⟩
  · constructor <;> norm_num [F0,M,cap,rad,solo]
  · constructor <;> norm_num [F0,M,cap,rad,solo]
  · norm_num [Shape.zeta,eps,delta]
  · norm_num [M,beta,mu,nu,J,phi,xi,delta] at u ⊢
    linarith
  · norm_num [M,beta]
  · norm_num [M,delta,eta,psi,J,xi]
  · norm_num [M,lamR,mu,L]
    linarith
  · norm_num [M,lamR,mu,L,delta,eta]
    linarith
  · norm_num [W,lamR,mu,L,L2,nu,J,phi,xi,delta]
  · norm_num [M,beta]
    linarith
  · simp [extra]
    norm_num [delta,rho]
  · norm_num [F1p,M,cfree,J,phi,xi,delta]
  · apply le_trans _ (mul_le_mul_of_nonneg_left (poly_one an) positiveM.le)
    norm_num [F1,M,cold,cfree,J,phi,xi,delta]

theorem bigPrices {a : ℝ} (al : 7 ≤ a) : Prices a bigH bigRow := by
  have u := upperLimit a
  have an : 0 ≤ a := by linarith
  have m := le_min an zero_le_one
  refine ⟨bigOK,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,fun _ => bigExp al⟩
  · constructor <;> norm_num [F0,cap,rad,solo]
  · constructor <;> norm_num [F0,cap,rad,solo]
  · norm_num [Shape.zeta,eps,delta]
  · norm_num [bigH,M,omegaP,beta,mu,nu,J,phi,xi,delta] at u ⊢
    linarith
  · norm_num [bigH,M,omegaP,beta]
  · norm_num [bigH,M,omegaP,delta,eta,psi,J,xi]
  · norm_num [bigH,M,omegaP,lamR,mu,L]
  · norm_num [bigH,M,omegaP,lamR,mu,L,delta,eta]
  · norm_num [W,lamR,mu,L,L2,nu,J,phi,xi,delta]
  · norm_num [bigH,M,omegaP,beta,min_eq_right (by linarith : 1 ≤ a)]
  · simp [extra]
    norm_num [delta,rho]
  · norm_num [F1p,bigH,M,omegaP,cold,cfree,J,phi,xi,delta]
  · apply le_trans _ (mul_le_mul_of_nonneg_left (poly_one an) positiveBig.le)
    norm_num [F1,bigH,M,omegaP,cold,J,xi,delta]

#print axioms smallPrices
#print axioms bigPrices
end
end Aloha.Tail
