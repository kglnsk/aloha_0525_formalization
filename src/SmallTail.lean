import TailMixed
import ScalarSums
namespace Aloha.Tail
open Price Pricing Scalar Shape
noncomputable section

theorem upperBase : 1+omegaP*Normal.kappa ≤ 55062750960375509/50000000000000000 := by
  apply Normal.baseBound.trans
  rw [show Numeric.base = 55062750960375509/50000000000000000 by decide +kernel]
  norm_num

theorem payment_nn (a : ℝ) : 0 ≤ omegaP*Normal.payment a :=
  mul_nonneg (by norm_num [omegaP]) (mul_nonneg (by norm_num) (le_max_left _ _))

theorem birth_nn (b : ℝ) : 0 ≤ birth b := mul_nonneg dp.le (sq_nonneg _)
theorem birthShare_nn {b : ℝ} (bn : 0 ≤ b) : 0 ≤ birthShare b :=
  div_nonneg (birth_nn b) (by positivity)

variable {a b : ℝ}

theorem smallSingleton (_an : 0 ≤ a) (al : a ≤ 1/20000) :
    g1 a M smallRow + smallRow.gs + smallRow.d0 + a*(delta+eta) ≤ 0 := by
  have B := upperBase
  have P := payment_nn a
  norm_num [g1,alpha,M,delta,eta,gamma]
  linarith

theorem smallFree (an : 0 ≤ a) (al : a ≤ 1/20000) :
    freeScore a M smallRow ≤ 0 := by
  have B : g1 a M smallRow ≤ 0 := by
    have H := smallSingleton an al
    have u := smallOK.basic
    linarith only [H,u.gs_nn,u.d0_nn,mul_nonneg an
      (by norm_num [delta,eta] : 0 ≤ delta+eta)]
  have t : 0 ≤ ∑' k, freeTerm a M k := tsum_nonneg (free_nn an (smallPrices an al))
  unfold freeScore
  have g : g0 a M smallRow + smallRow.g0 + a*smallRow.g1 ≤ 0 := by
    have P := payment_nn a
    norm_num [g0,alpha,M,delta]
    linarith
  linarith only [g,mul_nonpos_of_nonneg_of_nonpos an B,t,birth_nn a]

theorem smallMixed (ap : 0 < a) (al : a ≤ 1/20000) (bn : 0 ≤ b) (ba : b ≤ a) :
    Mixed a b M smallRow := by
  have p := smallPrices ap.le al
  apply mixedEnough p ap bn ba smallRow_aG
  · norm_num [beta]
  · norm_num [Y0,dotG,eta,delta,rho]
  · have l := piBound bn
    norm_num [Y1,lamR,mu,L,delta] at l ⊢
    linarith
  · norm_num [Ypast,beta,delta,eta,gamma,lamR,mu,L,win,phi,J,xi,max_le_iff]
    linarith
  · have z : b-rad ≤ 0 := by norm_num [rad]; linarith
    norm_num [survivorRate,survivor,max_eq_right z]
  · norm_num [M,delta,eta,psi]
  · unfold I0
    have g := mul_nonneg (by norm_num [omegaP] : 0 ≤ omegaP)
      (Normal.gain_nn (a:=a) (sub_nonneg.mpr ba))
    have l := mul_nonneg bn (by norm_num [delta,eta] : 0 ≤ delta+eta)
    linarith only [smallSingleton ap.le al,g,mul_nonneg betaPos.le bn,birthShare_nn bn,
      tailBound ap.le p bn ba,l]

theorem small (ap : 0 < a) (al : a ≤ 1/20000) : Tests a smallRow := by
  constructor
  · rw [smallH al]
    exact smallPrices ap.le al
  · rw [smallH al]
    exact smallFree ap.le al
  · intro b bn ba
    rw [smallH al]
    exact smallMixed ap al bn ba

#print axioms small
end
end Aloha.Tail
