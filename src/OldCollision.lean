import Extensions
/-! The exterior has an empty old query. Apply the two scalar prices
without dividing by r, s or the volume of feasible pairs. -/
namespace Aloha.Volume
open Finset
noncomputable section

/-- Two affine tests suffice for the exponential continuum test.
The lower bound v on exp u can be the second tangent. -/
theorem endpoints (a s F0 B F1 h u v : ℝ)
    (hs : 0 ≤ s) (ha : s ≤ a) (hh : 0 ≤ h) (hu : u ≤ 1) (hv : v ≤ Real.exp u)
    (left : F0 + a*B/3 ≤ h*v*(1-u+a/3))
    (right : F0 + a*F1 ≤ h*v*(1-u+a)) :
    F0 + (a-s)*B/3 + s*F1 ≤ h*Real.exp ((a+2*s)/3) := by
  let z := (a+2*s)/3
  have affine : F0 + (a-s)*B/3 + s*F1 ≤ h*v*(1-u+z) := by
    unfold z
    by_cases zero : a = 0
    · have sz : s = 0 := by linarith
      subst a s
      simpa using left
    · have ap : 0 < a := lt_of_le_of_ne (by linarith) (Ne.symm zero)
      apply (mul_le_mul_iff_right₀ ap).mp
      linarith [mul_le_mul_of_nonneg_left left (sub_nonneg.mpr ha),
        mul_le_mul_of_nonneg_left right hs]
  apply affine.trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hh
  have z0 : 0 ≤ z := by unfold z; linarith
  apply le_trans (mul_le_mul_of_nonneg_right hv (by linarith : 0 ≤ 1-u+z))
  calc
    _ ≤ Real.exp u * Real.exp (z-u) := mul_le_mul_of_nonneg_left
        (by linarith [Real.add_one_le_exp (z-u)]) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add,show u+(z-u) = z by ring]

theorem expTangent (x u v : ℝ) (hv : v ≤ Real.exp x) (h : 0 ≤ 1+u-x) :
    v*(1+u-x) ≤ Real.exp u := by
  apply (mul_le_mul_of_nonneg_right hv h).trans
  calc
    _ ≤ Real.exp x * Real.exp (u-x) := mul_le_mul_of_nonneg_left
        (by linarith [Real.add_one_le_exp (u-x)]) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add,show x+(u-x) = u by ring]

theorem oldBound (r s F0 F1 F1' h B V20 V30 V21 U0 U1 : ℝ)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hh : 0 ≤ h) (hB : B ≤ h) (v0 : 0 ≤ V20)
    (v3 : r/3*V20 ≤ V30) (v1 : s*V20 ≤ V21)
    (s0 : K 2 r * V20 + (V30-r/3*V20) ≤ U0)
    (s1 : K 2 r * K 1 s * V21 ≤ U1)
    (poly : F1 ≤ h * polynomial (r+s))
    (price : F0+r*B/3+s*F1' ≤ h*Real.exp ((r+3*s)/3)) :
    F0*V20+B*V30-h*U0 + F1*V21 + (F1'-F1)*s*V20 - h*U1 ≤ 0 := by
  have neg := sub_nonpos.mpr (poly.trans (mul_le_mul_of_nonneg_left (productPoly hr hs) hh))
  have exp : Real.exp ((r+3*s)/3) ≤ K 2 r * (1+s*K 1 s) := by
    rw [oneK1 hs,show (r+3*s)/3 = r/3+s by ring,Real.exp_add]
    exact mul_le_mul_of_nonneg_right (k2Exp hr) (Real.exp_pos _).le
  have first := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr
    (price.trans (mul_le_mul_of_nonneg_left exp hh))) v0
  have second := mul_nonpos_of_nonpos_of_nonneg neg (sub_nonneg.mpr v1)
  have discount := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hB) (sub_nonneg.mpr v3)
  linarith [mul_le_mul_of_nonneg_left s0 hh,mul_le_mul_of_nonneg_left s1 hh]

/-- V n is the volume V_(2+n,0), U i j is V_(2+i,1+j).
T₀ and T₁ are their total volumes over the two disjoint regions. -/
theorem oldCollision (r s F0 F1 F1' h B : ℝ) (V : ℕ → ℝ) (U : ℕ → ℕ → ℝ)
    (L : ℕ → ℝ) (T0 T1 : ℝ)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hh : 0 ≤ h) (hB : B ≤ h) (v0 : 0 ≤ V 0)
    (primary : Extends 2 r V) (mixed : s*V 0 ≤ U 0 0)
    (rows : ∀ i, Extends 1 s (U i)) (col : Extends 2 r (fun i => U i 0))
    (sv : HasSum V T0) (su : ∀ i, HasSum (U i) (L i)) (sl : HasSum L T1)
    (poly : F1 ≤ h * polynomial (r+s))
    (price : F0+r*B/3+s*F1' ≤ h*Real.exp ((r+3*s)/3)) :
    F0*V 0+B*V 1-h*T0 + F1*U 0 0 + (F1'-F1)*s*V 0 - h*T1 ≤ 0 := by
  apply oldBound r s F0 F1 F1' h B _ _ _ _ _ hr hs hh hB v0 _ mixed
    (extendCorrection hr primary sv) (extendProduct hr hs rows col su sl) poly price
  have step := primary 0
  norm_num at step
  linarith

#print axioms endpoints
#print axioms oldCollision
end
end Aloha.Volume
