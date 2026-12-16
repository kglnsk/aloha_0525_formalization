import Rates

/-! Direct rational proof for the actual choice of Φ. The analytic
lemma for a general C³ function is unnecessary for this certificate. -/
namespace Aloha.Shape
noncomputable section

def Phi (x : ℝ) := (1+4*x)/(1+6*x+6*x^2)
def tau (x : ℝ) := (1+6*x+12*x^2)/(1+6*x+6*x^2)^2
def piT (x : ℝ) := Phi x + 2*x*tau x
def Q (r l : ℝ) := r^3*(r+4*l)/(r^2+6*r*l+6*l^2)

@[simp] theorem zero_left (l : ℝ) : Q 0 l = 0 := by simp [Q]
@[simp] theorem zero_right (r : ℝ) : Q r 0 = r^2 := by
  by_cases e : r = 0
  · simp [e]
  · simp only [Q,mul_zero,zero_pow (by decide : 2 ≠ 0),add_zero]
    field_simp

theorem qNonneg {r l : ℝ} (hr : 0 ≤ r) (hl : 0 ≤ l) : 0 ≤ Q r l := by
  unfold Q
  positivity

theorem qScale {t : ℝ} (ht : 0 < t) (b : ℝ) :
    Q t (t*b) = t^2 * Phi b := by
  unfold Q Phi
  rw [show t^2+6*t*(t*b)+6*(t*b)^2 = t^2*(1+6*b+6*b^2) by ring]
  rw [div_mul_eq_div_div]
  field_simp

theorem qMono {r u l : ℝ} (hr : 0 ≤ r) (hu : 0 ≤ u) (hl : 0 ≤ l) :
    Q r l ≤ Q (r+u) l := by
  rcases hr.eq_or_lt with e|h
  · rw [← e,zero_left,zero_add]
    exact qNonneg hu hl
  · unfold Q
    field_simp
    apply sub_nonneg.mp
    ring_nf
    positivity

theorem qAnti {r l e : ℝ} (hr : 0 ≤ r) (hl : 0 ≤ l) (he : 0 ≤ e) :
    Q r (l+e) ≤ Q r l := by
  rcases hr.eq_or_lt with h|h
  · simp [← h]
  · unfold Q
    field_simp
    apply sub_nonneg.mp
    ring_nf
    positivity

theorem qSquare {r l : ℝ} (hr : 0 ≤ r) (hl : 0 ≤ l) : Q r l ≤ r^2 := by
  simpa using qAnti hr le_rfl hl

theorem qConvexDrop {u e t : ℝ} (hu : 0 ≤ u) (he : 0 ≤ e) (ht : 0 ≤ t) :
    Q u e - Q u (e+t) ≤ u^2-Q u t := by
  rcases hu.eq_or_lt with eq|h
  · simp [← eq]
  · unfold Q
    field_simp
    apply sub_nonneg.mp
    ring_nf
    positivity

theorem tau_nonneg {z : ℝ} (hz : 0 ≤ z) : 0 ≤ tau z := by unfold tau; positivity

theorem tangent {u l z : ℝ} (hu : 0 ≤ u) (hl : 0 ≤ l) (hz : 0 ≤ z) :
    piT z * u^2 - 2*tau z*u*l ≤ Q u l := by
  rcases hu.eq_or_lt with eq|p
  · simp [← eq]
  · have id :
        Q u l - (piT z * u^2 - 2*tau z*u*l) =
        6*u*(l-u*z)^2*(24*l*z^2+12*l*z+2*l+6*u*z^2+4*u*z+u) /
          ((u^2+6*u*l+6*l^2)*(1+6*z+6*z^2)^2) := by
      unfold Q piT Phi tau
      field_simp
      ring
    exact sub_nonneg.mp (by rw [id]; positivity)

theorem tauAnti {x y : ℝ} (hx : 0 ≤ x) (le : x ≤ y) : tau y ≤ tau x := by
  obtain ⟨d,hd,rfl⟩ := exists_nonneg_add_of_le le
  unfold tau
  field_simp
  apply sub_nonneg.mp
  ring_nf
  positivity

theorem slope {x : ℝ} (hx : 0 ≤ x) : Phi x + x*tau x ≤ 1/(1+x) := by
  unfold Phi tau
  field_simp
  apply sub_nonneg.mp
  ring_nf
  positivity

set_option maxHeartbeats 800000 in
/-- Write l/t=a+b, e/u=b. The numerator after clearing the positive
denominators has only nonnegative coefficients in a,b,t,u. -/
theorem orderedCut {t u a b : ℝ} (ht : 0 < t) (hu : 0 < u) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Q (t+u) (t*(a+b)+u*b) - Q t (t*(a+b)) - Q u (u*b) ≤
      2*t*u*(Phi (a+b)+a*tau (a+b)) := by
  rw [qScale ht,qScale hu]
  unfold Q Phi tau
  field_simp
  apply sub_nonneg.mp
  ring_nf
  positivity

theorem ordered {t u l e : ℝ} (ht : 0 < t) (hu : 0 < u) (_hl : 0 ≤ l) (he : 0 ≤ e)
    (le : e/u ≤ l/t) :
    Q (t+u) (l+e) - Q t l - Q u e ≤ 2*t*u/(1+l/t) := by
  obtain ⟨a,ha,eq⟩ := exists_nonneg_add_of_le le
  let b := e/u
  have hb : 0 ≤ b := div_nonneg he hu.le
  have h : l/t = a+b := by rw [← eq,add_comm]
  have t' : t*(a+b) = l := by rw [← h,mul_div_cancel₀ _ ht.ne']
  have u' : u*b = e := mul_div_cancel₀ _ hu.ne'
  have step := orderedCut ht hu ha hb
  rw [t',u'] at step
  apply step.trans
  rw [h,div_eq_mul_one_div]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have := mul_nonneg hb (tau_nonneg (add_nonneg ha hb))
  linarith [slope (add_nonneg ha hb)]

theorem cut {t u l e : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (hl : 0 ≤ l) (he : 0 ≤ e) :
    Q (t+u) (l+e)-Q t l-Q u e ≤ 2*t^2*u/(t+l) := by
  rcases ht.eq_or_lt with eq|tp
  · rw [← eq,zero_add,zero_left,sub_zero,add_comm l e]
    simpa using sub_nonpos.mpr (qAnti hu he hl)
  rcases hu.eq_or_lt with eq|up
  · rw [← eq,add_zero,zero_left,sub_zero]
    simpa using sub_nonpos.mpr (qAnti ht hl he)
  rw [show 2*t^2*u/(t+l) = 2*t*u/(1+l/t) by field_simp]
  rcases le_total (e/u) (l/t) with h|h
  · exact ordered tp up hl he h
  · have alt := ordered up tp he hl h
    rw [add_comm u t,add_comm e l,sub_right_comm,show 2*u*t = 2*t*u by ring] at alt
    exact alt.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (add_le_add_right h _))

/-- Finite-increment inequality for the rational potential. -/
theorem increment {t u l : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (hl : 0 ≤ l) :
    Q (t+u) l - Q t l ≤ (2*t*u+u^2) * ((t+u)/(t+u+l)) := by
  rcases hu.eq_or_lt with e|up
  · simp [← e]
  rcases ht.eq_or_lt with e|tp
  · rw [← e,zero_left,zero_add,mul_zero,zero_mul,zero_add,sub_zero]
    unfold Q
    field_simp
    apply sub_nonneg.mp
    ring_nf
    positivity
  · unfold Q
    field_simp
    apply sub_nonneg.mp
    ring_nf
    positivity

#print axioms cut
#print axioms tangent
#print axioms increment
end
end Aloha.Shape
