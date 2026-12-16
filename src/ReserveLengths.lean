import BoostedTrace

/-! Exact length bounds for the envelope of the proposals. No positive
lower bound on a query or on the common support is needed. -/
namespace Aloha.Price
open Scalar
noncomputable section

variable {a b u : ℝ}

theorem f_anti (e : a ≤ b) : f b ≤ f a := by
  by_cases h : a ≤ L
  · rw [show f a = 1 from if_pos h]
    exact (f_range _).2
  have p := lt_of_not_ge h
  have m : y0 < L := by norm_num [y0,L]
  rw [f,f,if_neg h,if_neg (p.trans_le e).not_ge]
  exact div_le_div_of_nonneg_left (sub_nonneg.mpr m.le)
    (sub_pos.mpr (m.trans p)) (by linarith)

theorem f2_anti (e : a ≤ b) : f2 b ≤ f2 a := by
  by_cases h : a ≤ L2
  · rw [show f2 a = 1 from if_pos h]
    exact (f2_range _).2
  have p := lt_of_not_ge h
  have m : 0 < L2 := by norm_num [L2]
  rw [f2,f2,if_neg h,if_neg (p.trans_le e).not_ge]
  exact div_le_div_of_nonneg_left m.le (m.trans p) e

theorem ordinary_length (h : u+b ≤ a) : u * f a ≤ L - min b y0 := by
  have eb := min_le_left b y0
  have ey := min_le_right b y0
  have m : y0 < L := by norm_num [y0,L]
  unfold f
  split
  · linarith
  next l =>
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by linarith : 0 < a-y0)).mpr
    linarith only [mul_nonneg (show 0 ≤ a-u-min b y0 by linarith) (sub_nonneg.mpr m.le),
      mul_nonneg (sub_nonneg.mpr ey) (sub_nonneg.mpr (le_of_not_ge l))]

theorem ordinary_pi (h : u+b ≤ a) : u * (mu * f a) ≤ Pi b := by
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (ordinary_length h) mupos.le

theorem ordinary_cap (h : u ≤ a) : u * (mu * f a) ≤ lamR := by
  have e := ordinary_pi (u:=u) (b:=0) (a:=a) (by linarith)
  simpa [Pi,min_eq_left (show 0 ≤ y0 by norm_num [y0]),lamR] using e

theorem bonus_length (h : u ≤ a) : u * f2 a ≤ L2 := by
  unfold f2
  split
  · linarith
  next n =>
    have p : 0 < L2 := by norm_num [L2]
    rw [← mul_div_assoc]
    exact (div_le_iff₀ (p.trans (lt_of_not_ge n))).mpr
      (by rw [mul_comm L2]; exact mul_le_mul_of_nonneg_right h p.le)

theorem last_rate (a : ℝ) :
    max (rho - initial a) 0 ≤ (delta-beta) * f a := by
  have k := mul_nonneg (sub_nonneg.mpr
    (by norm_num [delta,beta] : beta ≤ delta)) (f_range a).1
  apply max_le _ k
  unfold initial
  linarith only [mul_nonneg (sub_nonneg.mpr (by norm_num [rho,beta,mu] : rho-beta ≤ mu))
    (sub_nonneg.mpr (f_range a).2),
    mul_nonneg nupos.le (sub_nonneg.mpr (f2_range a).2),
    mul_nonneg (sub_nonneg.mpr (by norm_num [rho,delta] : rho ≤ delta)) (f_range a).1]

theorem last_length (h : u ≤ a) : u * ((delta-beta) * f a) ≤ (delta-beta)*L := by
  have l := ordinary_length (u:=u) (a:=a) (b:=0) (by linarith)
  rw [min_eq_left (show 0 ≤ y0 by norm_num [y0]),sub_zero] at l
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left l (by norm_num [delta,beta])

theorem single_net {n : Pricing.Profile} (p : Pricing.Basic n) (bn : 0 ≤ b) :
    Pi b + J*L2 - win ≤ max (delta-rho-n.mix-n.sigma*b) 0 := by
  by_cases e : b ≤ y0
  · rw [Pi,min_eq_left e]
    apply le_max_of_le_left
    have := p.mix_b
    unfold lamR at this
    linarith only [this,mul_le_mul_of_nonneg_right p.sigma_le bn]
  rw [Pi,min_eq_right (le_of_not_ge e)]
  apply le_max_of_le_right
  norm_num [mu,L,y0,J,xi,delta,L2,win,beta,phi]

#print axioms ordinary_pi
#print axioms single_net
#print axioms last_rate
end
end Aloha.Price
