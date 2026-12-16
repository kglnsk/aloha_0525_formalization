import GainFormula
import LogConstants

/-! Payment for a long obstructing collision. -/
namespace Aloha.Clock
open Real Normal MeasureTheory
noncomputable section

def duration (x T : ℝ) := ∫ u in (0:ℝ)..T, exp (-x*u)
def L : ℝ := 15/10

variable {a b c d x y T : ℝ}

theorem cost_nn (d : ℝ) : 0 ≤ payment d :=
  mul_nonneg (by norm_num) (le_max_left _ _)
theorem bitsPos : 0 < log 2 := log_pos (by norm_num)
theorem lp : 0 < L := by norm_num [L]

theorem dur_nn (x : ℝ) (tn : 0 ≤ T) : 0 ≤ duration x T :=
  intervalIntegral.integral_nonneg tn (fun _ _ => (exp_pos _).le)

theorem dur_anti (tn : 0 ≤ T) (xy : x ≤ y) : duration y T ≤ duration x T := by
  apply intervalIntegral.integral_mono_on tn
  · apply Continuous.intervalIntegrable; fun_prop
  · apply Continuous.intervalIntegrable; fun_prop
  intro u hu
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg xy) hu.1)

theorem dur_eq (xp : 0 < x) (T : ℝ) : duration x T = 1/x-exp (-x*T)/x := by
  have q := Moment.mul_I0 (-x) T
  simp only [Moment.I,pow_zero,one_mul,neg_mul] at q
  unfold duration
  field_simp
  linarith

theorem dur_diff (tn : 0 ≤ T) (xp : 0 < x) (xy : x ≤ y) :
    duration x T - duration y T ≤ 1/x-1/y := by
  have u := div_le_div₀ (exp_pos _).le (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg xy) tn)) xp xy
  rw [dur_eq xp,dur_eq (xp.trans_le xy)]
  linarith

theorem shortClock (a : ℝ) (h : clock a ≠ 0) : a ≤ 122/100 := by
  unfold clock at h
  split_ifs at h <;> first | contradiction | linarith

theorem slope (n : 0 ≤ c) (l : L ≤ d) :
    c*(1/(L+c)-1/(d+c)) ≤ (d-L)/(4*L) := by
  have p := lp
  have r : 0 < d := p.trans_le l
  have q := mul_le_mul_of_nonneg_left (add_le_add_left l c) (by linarith : 0 ≤ c+L)
  have f : 4*L*c ≤ (L+c)*(d+c) := by linarith [sq_nonneg (c-L)]
  have g := mul_le_mul_of_nonneg_right f (sub_nonneg.mpr l)
  field_simp
  linarith

theorem cap (n : 0 ≤ c) (k : c ≤ 122/100) (l : L ≤ d) :
    c*(1/(L+c)-1/(d+c)) ≤ (122/100)/(L+122/100) := by
  have p := lp
  have r : 0 < d := p.trans_le l
  have q : c/(L+c) ≤ (122/100)/(L+122/100) := by
    field_simp
    linarith [mul_le_mul_of_nonneg_left k p.le]
  apply le_trans _ q
  rw [mul_sub,mul_one_div]
  exact sub_le_self _ (by positivity)

theorem pay (n : 0 ≤ c) (k : c ≤ 122/100) (l : L ≤ d) :
    2*log 2*(c*(1/(L+c)-1/(d+c))) ≤ payment d := by
  have bp := bitsPos
  by_cases cut : d ≤ 43/10
  · apply le_trans (mul_le_mul_of_nonneg_left (slope n l) (by positivity))
    rw [payment,min_eq_right cut,max_eq_right (show 0 ≤ d-15/10 from sub_nonneg.mpr l)]
    have z := mul_le_mul_of_nonneg_right bitSlope (sub_nonneg.mpr l)
    unfold L at *
    linarith
  apply le_trans (mul_le_mul_of_nonneg_left (cap n k l) (by positivity))
  rw [payment,min_eq_left (le_of_not_ge cut),← show payment (43/10) =
    37/160*max 0 (43/10-15/10) by simp [payment]]
  simpa only [L,← mul_div_assoc] using bitCap

def loss (a c d : ℝ) := log 2*(duration (L+c) (clock a)-duration (d+c) (clock a))

theorem debit {r : ℝ} (rn : 0 ≤ r) (rc : r ≤ c) (ca : c ≤ a) (d : ℝ) :
    r*loss a c d ≤ payment d/2 := by
  have pn := cost_nn d
  by_cases t : clock a = 0
  · simp [loss,duration,t]; positivity
  have cn := rn.trans rc
  have bp := bitsPos
  unfold loss
  rcases le_total d L with l|l
  · have u := dur_anti (clock_nn a) (add_le_add_left l c)
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos rn
      (mul_nonpos_of_nonneg_of_nonpos bp.le (sub_nonpos.mpr u))) (by positivity)
  have u := dur_anti (clock_nn a) (add_le_add_left l c)
  have p := dur_diff (clock_nn a) (show 0 < L+c by linarith [lp]) (add_le_add_left l c)
  apply le_trans (mul_le_mul_of_nonneg_right rc (mul_nonneg bp.le (sub_nonneg.mpr u)))
  have f := mul_le_mul_of_nonneg_left p (mul_nonneg cn bp.le)
  linarith only [f,pay cn (ca.trans (shortClock a t)) l]

#print axioms debit
end
end Aloha.Clock
