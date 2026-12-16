import LogConstants
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! The three normalizer expressions control the reference tree one step
at a time. Cell masses here omit the common factor exp(-x). -/
namespace Aloha.Reference
open Real Normal Price
noncomputable section

theorem overlap {a r : ℝ} (ap : 0 < a) (rn : 0 ≤ r) (ra : r ≤ a) (u : ℝ) :
    r/a*(1-exp (-a*u)) ≤ 1-exp (-r*u) := by
  have t := div_nonneg rn ap.le
  have d := sub_nonneg.mpr ((div_le_one ap).mpr ra)
  have z := convexOn_exp.2 (Set.mem_univ (-a*u)) (Set.mem_univ 0) t d (by ring)
  rw [smul_eq_mul,smul_eq_mul,mul_zero,add_zero,exp_zero,smul_eq_mul,smul_eq_mul,
    show r/a*(-a*u) = -r*u by field_simp] at z
  linarith

def many (x : ℝ) := exp x-1-x
def weight1 (v p : ℝ) := (1-p)*exp v
def weight2 (x v p : ℝ) := p*x*exp v/many x

theorem success {x : ℝ} (xp : 0 < x) (v p : ℝ) :
    x*weight1 v p+many x*weight2 x v p = x*exp v := by
  unfold weight1 weight2
  rw [mul_div_cancel₀ _ (show many x ≠ 0 from (denom xp).2.ne')]
  ring

theorem singleton {x y d : ℝ} (xp : 0 < x) (yn : 0 ≤ y) (yx : y ≤ x)
    (admitted : exp x*(1-exp (-y)) ≤ y+d) : y*many x ≤ x*d := by
  have h := overlap xp yn yx 1
  simp only [mul_one,exp_neg] at h
  rw [div_mul_eq_mul_div,div_le_iff₀ xp] at h
  have z := mul_le_mul_of_nonneg_left h (exp_pos x).le
  have q := mul_le_mul_of_nonneg_left admitted xp.le
  rw [exp_neg] at q
  have eq : exp x*(y*(1-(exp x)⁻¹)) = y*(exp x-1) := by field_simp
  rw [eq] at z
  unfold many
  linarith

def value (x u v p a b c : ℝ) :=
  a*exp u + b*weight1 v p + c*(1+weight2 x v p)

theorem free (x u v p : ℝ) (xp : 0 < x) :
    value x u v p 1 x (many x) = exp x * first x u v := by
  rw [value,first,mul_add (exp x),mul_div_cancel₀ _ (exp_pos x).ne']
  have := success xp v p
  unfold many at *
  linarith

theorem saturated (x v p : ℝ) (xp : 0 < x) :
    x*weight1 v p + many x*(1+weight2 x v p) = (x+many x)*second x v := by
  rw [second,show x+many x = exp x-1 by unfold many; ring,
    mul_add (exp x-1),mul_div_cancel₀ _ (denom xp).1.ne']
  have := success xp v p
  unfold many at *
  linarith

theorem restricted {x y d u v p z : ℝ} (xp : 0 < x) (yn : 0 ≤ y)
    (h : y*many x ≤ x*d) (l : second x v ≤ z) (r : third x v p ≤ z) :
    value x u v p 0 y d ≤ (y+d)*z := by
  have a := mul_le_mul_of_nonneg_left l (add_nonneg xp.le (show 0 ≤ many x from (denom xp).2.le))
  change 1 + weight2 x v p ≤ z at r
  rw [← saturated x v p xp] at a
  apply le_of_mul_le_mul_left _ xp
  unfold value
  linarith only [mul_le_mul_of_nonneg_left a yn,
    mul_le_mul_of_nonneg_left r (sub_nonneg.mpr h)]

/-- Allowed exterior histories. If there are requirements, y = λ s.
All configurations hitting that singleton region are then feasible. -/
def Allowed (x k₀ k₁ k₂ : ℝ) : Prop :=
  (k₀ = 1 ∧ k₁ = x ∧ k₂ = many x) ∨
    (k₀ = 0 ∧ 0 ≤ k₁ ∧ k₁ ≤ x ∧ exp x*(1-exp (-k₁)) ≤ k₁+k₂)

theorem submass {a k₀ k₁ k₂ : ℝ} (ap : 0 < a) (h : Allowed (lam*a) k₀ k₁ k₂)
    (u v : ℝ) :
    value (lam*a) u v (chance a (clock a)) k₀ k₁ k₂ / Z a u v (clock a) ≤ k₀+k₁+k₂ := by
  have xp := mul_pos lam_pos ap
  rw [div_le_iff₀ (Z_pos ap (clock_nn _))]
  unfold Z
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,n,l,d⟩
  · rw [free _ _ _ _ xp, show 1+lam*a+many (lam*a) = exp (lam*a) by unfold many; ring]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) (exp_pos _).le
  rw [zero_add]
  exact restricted xp n (singleton xp n l d) ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _))

#print axioms submass
end
end Aloha.Reference
