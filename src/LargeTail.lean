import SmallTail

/-! A shorter large-length argument for (F) and (I). Only the term
n=4 of each subtracted Poisson series is needed. -/
namespace Aloha.Tail
open Price Pricing Scalar Shape
noncomputable section

variable {a b v : ℝ}

theorem fourPoints (al : 7 ≤ a) :
    1+omegaP*Normal.kappa+a*(alpha+delta+eta) ≤ bigH*a^3/24 := by
  have B := upperBase
  have an : 0 ≤ a := by linarith
  have v := mul_nonneg (mul_nonneg an (by linarith : 0 ≤ a-7)) (by linarith : 0 ≤ a+7)
  have f : 1/2 ≤ bigH := by norm_num [bigH,M,omegaP]
  have z := mul_le_mul_of_nonneg_right f (show 0 ≤ a^3 by positivity)
  norm_num [alpha,delta,eta]
  linarith

theorem fourthFree (al : 7 ≤ a) :
    a*(bigH*a^3/24) ≤ ∑' k, freeTerm a bigH k := by
  have n : 0 ≤ a := by linarith
  have l := bigPrices al
  have u := (free_summable n l).sum_le_tsum {2} (fun k _ => free_nn n l k)
  rw [Finset.sum_singleton] at u
  apply le_trans _ u
  norm_num [freeTerm,hn,Nat.factorial]
  apply le_of_eq
  ring

theorem fourthMixed (al : 7 ≤ a) (vn : 0 ≤ v) (vu : v ≤ 1) :
    bigH*a^3/24 ≤ ∑' k, essentialTerm a bigH v k := by
  have n : 0 ≤ a := by linarith
  have l := bigPrices al
  have u := (essential_summable n l vn vu).sum_le_tsum {2} (fun k _ => essential_nn n l vn k)
  rw [Finset.sum_singleton] at u
  apply le_trans _ u
  have g : 1 ≤ geometric v 4 := by
    unfold geometric
    simpa using Finset.single_le_sum (f:=fun i => v^i)
      (s:=Finset.range 4) (fun i _ => by positivity) (show 0 ∈ Finset.range 4 by decide)
  have hp := positiveBig
  have h := le_mul_of_one_le_right (show 0 ≤ bigH*a^3/24 by positivity) g
  simpa only [essentialTerm,hn,show (2:ℕ)+2=4 by rfl,show (2:ℕ)+1=3 by rfl,
    show (4:ℕ).factorial = 24 by decide,Nat.cast_ofNat,if_neg (by decide : (4:ℕ) ≠ 3),sub_zero] using h

theorem largeFree (al : 7 ≤ a) : freeScore a bigH bigRow ≤ 0 := by
  have an : 0 ≤ a := by linarith
  have h := positiveBig.le
  have q : g0 a bigH bigRow ≤ alpha*a := by
    rw [g0,bigRow_ell0,mul_zero]
    linarith [payment_nn a]
  have s : alpha+g1 a bigH bigRow ≤ bigH*a^3/24 := by
    rw [g1,bigRow_ell1,mul_zero]
    have l := mul_nonneg an (by norm_num [delta,eta] : 0 ≤ delta+eta)
    linarith only [fourPoints al,payment_nn a,h,l]
  rw [freeScore,bigRow_g0,bigRow_g1]
  linarith only [q,mul_le_mul_of_nonneg_left s an,fourthFree al,birth_nn a]

theorem survivor_le (bn : 0 ≤ b) : survivorRate b ≤ delta := by
  rcases bn.eq_or_lt with e|e
  · rw [← e,survivorRate,div_zero]
    exact dp.le
  rw [survivorRate,div_le_iff₀ e,survivor]
  exact mul_le_mul (by norm_num [solo,delta]) (max_le (by linarith [rp]) bn)
    (le_max_right _ _) dp.le

theorem largeMixed (al : 7 ≤ a) (bn : 0 ≤ b) (ba : b ≤ a) :
    Mixed a b bigH bigRow := by
  have ap : 0 < a := by linarith
  apply mixedEnough (bigPrices al) ap bn ba bigRow_aG
  · norm_num [beta]
  · norm_num [Y0,dotG,eta,delta,rho]
  · have l := piBound bn
    norm_num [Y1,lamR,mu,L,delta] at l ⊢
    linarith
  · norm_num [Ypast,beta,delta,eta,gamma,lamR,mu,L,win,phi,J,xi,max_le_iff]
  · rw [bigRow_d0]
    exact survivor_le bn
  · norm_num [bigH,M,omegaP,delta,eta,psi]
  · have cn := sub_nonneg.mpr ba
    have y := fourthMixed al (div_nonneg cn ap.le) ((div_le_one ap).mpr (sub_le_self _ bn))
    have g := mul_nonneg (by norm_num [omegaP] : 0 ≤ omegaP) (Normal.gain_nn (a:=a) cn)
    have l := mul_nonneg bn (by norm_num [delta,eta] : 0 ≤ delta+eta)
    rw [I0,g1,bigRow_ell1,bigRow_gs,bigRow_d0,mul_zero]
    linarith only [g,y,fourPoints al,payment_nn a,positiveBig,l,mul_nonneg betaPos.le bn,
      birthShare_nn bn,(by norm_num [delta,alpha] : delta ≤ alpha)]

theorem large (al : 7 ≤ a) : Tests a bigRow := by
  constructor
  · rw [largeH al]
    exact bigPrices al
  · rw [largeH al]
    exact largeFree al
  · intro b bn ba
    rw [largeH al]
    exact largeMixed al bn ba

#print axioms fourPoints
#print axioms large
end
end Aloha.Tail
