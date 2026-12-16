import PairValue
/-! The three discounts and the minimum over the available
outside length t. No derivatives or infimum assumptions. -/
namespace Aloha.Shape
open Price
noncomputable section

def survivor (r : ℝ) := solo * max (r-rad) 0
def survivorRate (r : ℝ) := survivor r/r
def p0 (w : ℝ) := w/(2*cap)*(1+w/cap)
def rebate (w : ℝ) := solo*(1-rad/cap*(1+w/cap))
def near (c w : ℝ) := c*w/(2*rad)
def middle (c w : ℝ) := c*p0 w+rebate w
def far (D w : ℝ) := D*w/(2*cap)+rebate 0
def candidate (D d c w : ℝ) := d-min (near c w) (min (middle c w) (far D w))

theorem rp : 0 < rad := by norm_num [rad]
theorem sp : 0 < solo := by norm_num [solo]
theorem rq : rad < cap := by norm_num [rad,cap]

theorem survivorNonneg (x : ℝ) : 0 ≤ survivor x := mul_nonneg sp.le (le_max_right _ _)
theorem survivorMono {r t : ℝ} (h : r ≤ t) : survivor r ≤ survivor t :=
  mul_le_mul_of_nonneg_left (max_le_max (sub_le_sub_right h _) le_rfl) sp.le

theorem middleId (c w : ℝ) :
    middle c w - solo = (c*w-2*solo*rad)*(1+w/cap)/(2*cap) := by
  unfold middle p0 rebate
  ring

theorem hiddenId (c w : ℝ) :
    middle c w - near c w = (solo-near c w)*(1-rad/cap*(1+w/cap)) := by
  have q := cp
  have r := rp
  unfold middle near p0 rebate
  field_simp
  ring

variable {c d u w t D k : ℝ}

theorem middleEnd (hw : 0 ≤ w) (expensive : solo < k) (hm : k ≤ middle c w) :
    2*(cap-w)*(k-solo) ≤ c*w-2*solo*rad := by
  have q := cp
  have id := middleId c w
  have pos : 0 < c*w-2*solo*rad := by
    have rhs : 0 < (c*w-2*solo*rad)*(1+w/cap)/(2*cap) := by linarith
    by_contra n
    have := div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt n) (by positivity : 0 ≤ 1+w/cap))
      (by positivity : 0 ≤ 2*cap)
    linarith
  by_cases wc : w ≤ cap
  · have le := mul_le_mul_of_nonneg_left (sub_le_sub_right hm solo)
      (by linarith : 0 ≤ 2*(cap-w))
    apply le.trans
    rw [id]
    have eq : 2*(cap-w)*((c*w-2*solo*rad)*(1+w/cap)/(2*cap)) =
        (c*w-2*solo*rad)*(1-(w/cap)^2) := by field_simp; ring
    rw [eq]
    linarith [mul_nonneg pos.le (sq_nonneg (w/cap))]
  · have h := mul_nonpos_of_nonpos_of_nonneg (by linarith : 2*(cap-w) ≤ 0)
      (sub_nonneg.mpr expensive.le)
    exact h.trans pos.le

theorem discountBudget (ht : 0 ≤ t) (hu : 0 ≤ u) (uw : u ≤ w) (tq : t+u ≤ cap)
    (cn : 0 ≤ c) (cd : c ≤ D) (kn : k ≤ near c w)
    (km : k ≤ middle c w) (kf : k ≤ far D w) :
    2*t*k ≤ D*w-(D-c)*u+2*survivor t := by
  have r := rp
  have q := cp
  have hw := hu.trans uw
  have nearK : 2*rad*k ≤ c*w := by
    unfold near at kn
    linarith [(le_div_iff₀ (by positivity : 0 < 2*rad)).mp kn]
  have low : c*w ≤ D*w-(D-c)*u := by
    linarith [mul_nonneg (sub_nonneg.mpr cd) (sub_nonneg.mpr uw)]
  by_cases tr : t ≤ rad
  · by_cases nk : 0 ≤ k
    · linarith [mul_le_mul_of_nonneg_right tr nk,survivorNonneg t]
    · linarith [mul_nonpos_of_nonneg_of_nonpos ht (le_of_not_ge nk),
        mul_nonneg cn hw,survivorNonneg t]
  have s : survivor t = solo*(t-rad) := by
    rw [survivor,max_eq_left (by linarith : 0 ≤ t-rad)]
  rw [s]
  by_cases cheap : k ≤ solo
  · linarith [mul_le_mul_of_nonneg_left cheap (show 0 ≤ t-rad by linarith)]
  have kmid := middleEnd hw (lt_of_not_ge cheap) km
  have kfar : 2*cap*(k-solo) ≤ D*w-2*solo*rad := by
    unfold far rebate at kf
    field_simp at kf
    apply (mul_le_mul_iff_right₀ q).mp
    linarith
  have adjust : 2*t*(k-solo) ≤ 2*(cap-u)*(k-solo) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have both : 2*(cap-u)*(k-solo) ≤ D*w-(D-c)*u-2*solo*rad := by
    by_cases zero : w = 0
    · have zu : u = 0 := by linarith
      rw [zu]
      linarith
    · have wp : 0 < w := lt_of_le_of_ne hw (Ne.symm zero)
      apply (mul_le_mul_iff_right₀ wp).mp
      linarith [mul_le_mul_of_nonneg_left kfar (sub_nonneg.mpr uw),
        mul_le_mul_of_nonneg_left kmid hu]
  linarith

theorem idleBudget {pay : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (uw : u ≤ w)
    (tq : t+u ≤ cap) (cn : 0 ≤ c) (cd : c ≤ D) (p : candidate D d c w ≤ pay) :
    2*t*d-D*w+(D-c)*u ≤ 2*t*pay+2*survivor t := by
  have h : d-pay ≤ min (near c w) (min (middle c w) (far D w)) := by
    unfold candidate at p
    linarith
  obtain ⟨n,h'⟩ := le_min_iff.mp h
  obtain ⟨m,f⟩ := le_min_iff.mp h'
  linarith [discountBudget ht hu uw tq cn cd n m f]

theorem survivorDrop {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    survivor (t+u)-survivor t ≤ solo*u ∧
    survivor (t+u)-survivor t ≤ survivor u + solo*u*t/rad := by
  have k := sp
  have r := rp
  have bound : max (t+u-rad) 0 - max (t-rad) 0 ≤ u := by
    rcases le_total (t-rad) 0 with l|l
    · rw [max_eq_right l,sub_zero]
      exact max_le (by linarith) hu
    · rw [max_eq_left l,max_eq_left (by linarith : 0 ≤ t+u-rad)]
      linarith
  have f : survivor (t+u)-survivor t ≤ solo*u := by
    unfold survivor
    linarith [mul_le_mul_of_nonneg_left bound k.le]
  refine ⟨f,?_⟩
  by_cases l : rad ≤ t
  · have le : solo*u ≤ solo*u*t/rad := (le_div_iff₀ r).mpr
      (mul_le_mul_of_nonneg_left l (by positivity))
    linarith [survivorNonneg u]
  have h : rad * max (t+u-rad) 0 ≤ rad * max (u-rad) 0 + u*t := by
    rcases le_total (t+u-rad) 0 with m|m
    · rw [max_eq_right m,mul_zero]
      have := le_max_right (u-rad) 0
      positivity
    rw [max_eq_left m]
    rcases le_total (u-rad) 0 with n|n
    · rw [max_eq_right n]
      linarith [mul_nonneg (show 0 ≤ rad-u by linarith) (show 0 ≤ rad-t by linarith)]
    · rw [max_eq_left n]
      linarith [mul_nonneg n ht]
  unfold survivor
  rw [max_eq_right (by linarith : t-rad ≤ 0)]
  field_simp
  linarith [mul_le_mul_of_nonneg_left h k.le]

#print axioms idleBudget
#print axioms survivorDrop
end
end Aloha.Shape
