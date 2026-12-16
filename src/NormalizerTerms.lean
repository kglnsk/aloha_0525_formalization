import LogCurvature
/-! Express every branch of Z as a sum of exponentials. The affine
interpolant of the two log weights can then be used directly. -/
namespace Aloha.Normal
open Real Aloha.Matrix Price
noncomputable section

def idle (x u : ℝ) := u-x
def success (x v : ℝ) := v+log x-x
def collision (x : ℝ) := R x+2*log x-x
def extra (x v k : ℝ) := H (k*x)-log (k*x)+log k+v-R x

theorem exp_R {x : ℝ} (p : 0 < x) : exp (R x) = G x/x^2 := by
  rw [R,exp_sub,exp_log (Gpos p),two_mul,exp_add,exp_log p,sq]

theorem exp_H {x : ℝ} (p : 0 < x) : exp (H x) = (exp x-1)/exp x := by
  rw [H,exp_sub,exp_log (denom p).1]

theorem exp_success {x : ℝ} (p : 0 < x) (v : ℝ) :
    exp (success x v) = exp v*x/exp x := by
  rw [success,exp_sub,exp_add,exp_log p]

theorem exp_collision {x : ℝ} (p : 0 < x) : exp (collision x) = G x/exp x := by
  rw [collision,R,sub_add_cancel,exp_sub,exp_log (Gpos p)]

theorem first_exp {x : ℝ} (p : 0 < x) (u v : ℝ) :
    first x u v = exp (idle x u)+exp (success x v)+exp (collision x) := by
  rw [idle,exp_sub,exp_success p,exp_collision p]
  unfold first G
  field_simp
  ring

theorem second_exp {x : ℝ} (p : 0 < x) (v : ℝ) :
    second x v = exp (success x v-H x)+exp (collision x-H x) := by
  rw [exp_sub,exp_sub,exp_success p,exp_collision p,exp_H p]
  have d := (denom p).1
  unfold second G
  field_simp
  ring

theorem third_exp {x k : ℝ} (p : 0 < x) (kp : 0 < k) (v : ℝ) :
    third x v (1-exp (-(k*x))) = exp 0 + exp (extra x v k) := by
  have t := mul_pos kp p
  have g := Gpos p
  rw [extra,exp_sub,exp_add,exp_add,exp_sub,exp_H t,exp_R p,exp_log t,exp_log kp,exp_neg,exp_zero]
  change 1 + (1 - (exp (k*x))⁻¹) * x * exp v / G x = _
  field_simp

theorem zero_third (x v : ℝ) : third x v (1-exp (-((0:ℝ)*x))) = 1 := by simp [third]

variable {l r t k e : ℝ}

theorem collision_chord (lp : 0 < l) (lr : l ≤ r) (t0 : 0 ≤ t) (t1 : t ≤ 1)
    (bound : (r-l)^2/(4*l^2) ≤ e) :
    collision (lerp t l r) ≤ lerp t (collision l) (collision r)+e := by
  have a := R_chord lp lr t0 t1
  have b := log_chord lp lr t0 t1
  rw [show (1/l^2)*(r-l)^2/8 = ((r-l)^2/(4*l^2))/2 by ring] at b
  unfold collision lerp at *
  linarith

theorem success_chord (lp : 0 < l) (lr : l ≤ r) (t0 : 0 ≤ t) (t1 : t ≤ 1)
    (bound : (r-l)^2/(4*l^2) ≤ e) (u v : ℝ) :
    success (lerp t l r) (lerp t u v) ≤ lerp t (success l u) (success r v)+e := by
  have b := log_chord lp lr t0 t1
  rw [show (1/l^2)*(r-l)^2/8 = ((r-l)^2/(4*l^2))/2 by ring] at b
  have en : 0 ≤ e := le_trans (by positivity) bound
  unfold success lerp at *
  linarith

theorem extra_chord (lp : 0 < l) (lr : l ≤ r) (t0 : 0 ≤ t) (t1 : t ≤ 1)
    (kp : 0 < k) (bound : (r-l)^2/32 ≤ e) (u v : ℝ) :
    extra (lerp t l r) (lerp t u v) k ≤ lerp t (extra l u k) (extra r v k)+e := by
  have a := invR_chord lp lr t0 t1
  have b := Hlog_chord (mul_pos kp lp) (mul_le_mul_of_nonneg_left lr kp.le) t0 t1
  rw [show lerp t (k*l) (k*r) = k*lerp t l r by unfold lerp; ring] at b
  unfold extra lerp at *
  linarith

end
end Aloha.Normal
