import NormalCore
namespace Aloha.Normal
open Real Price
noncomputable section

def kappa := lam-1-log lam

theorem kappa_pos : 0 ≤ kappa :=
  sub_nonneg.mpr (log_le_sub_one_of_pos lam_pos)

theorem bits_range : 693/1000 < log 2 ∧ log 2 < 6932/10000 := by
  have v := Numeric.constantsVerified
  simp only [Numeric.constants,List.all_cons,List.all_nil,Bool.and_eq_true,decide_eq_true_eq] at v
  obtain ⟨⟨a,b,_⟩,c,d,_⟩ := v
  have e := lt_of_le_of_lt (ExpBox.enclosure a).2.2 ((Rat.cast_lt (K:=ℝ)).mpr c)
  have f := lt_of_lt_of_le ((Rat.cast_lt (K:=ℝ)).mpr d) (ExpBox.enclosure b).2.1
  constructor
  · rw [lt_log_iff_exp_lt (by norm_num : (0:ℝ) < 2)]
    simpa [Numeric.bits] using e
  · rw [log_lt_iff_lt_exp (by norm_num : (0:ℝ) < 2)]
    simpa [Numeric.bitsHi] using f

theorem baseBound : 1+omegaP*kappa ≤ (Numeric.base:ℝ) := by
  have v := Numeric.constantsVerified
  simp only [Numeric.constants,List.all_cons,List.all_nil,Bool.and_eq_true,decide_eq_true_eq] at v
  obtain ⟨⟨_,_,a,_⟩,_,_,b,_⟩ := v
  have t := (ExpBox.enclosure a).2.2.trans ((Rat.cast_le (K:=ℝ)).mpr b)
  rw [Numeric.cast_lam] at t
  have l := (le_log_iff_exp_le lam_pos).mpr t
  simp only [Numeric.base,Rat.cast_add,Rat.cast_one,Rat.cast_mul,Rat.cast_sub,
    Numeric.cast_omegaP,Numeric.cast_lam,kappa]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (sub_le_sub_left l _)
    (by norm_num [omegaP] : 0 ≤ omegaP)) _

theorem bitSlope : log 2 / (2*(15/10)) ≤ 37/160 := by linarith [bits_range.2]

theorem bitCap : 2*log 2*(122/100)/(15/10+122/100) ≤ payment (43/10) := by
  norm_num [payment]
  linarith [bits_range.2]

#print axioms bits_range
#print axioms baseBound
end
end Aloha.Normal
