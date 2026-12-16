import Normalizer
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! A common quadratic error for every term can be carried through
sums of exponentials, with no factor for the number of terms. -/
namespace Aloha.Normal
open Real Aloha.Matrix Set
noncomputable section

theorem exp_chord {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (u v : ℝ) :
    exp (lerp t u v) ≤ lerp t (exp u) (exp v) :=
  convexOn_exp.2 (mem_univ _) (mem_univ _) (sub_nonneg.mpr t1) t0 (by ring)

theorem chord {l r t k : ℝ} (lp : 0 < l) (lr : l ≤ r) (t0 : 0 ≤ t) (t1 : t ≤ 1)
    (kp : 0 ≤ k) (f f' f'' : ℝ → ℝ)
    (d : ∀ x, 0 < x → HasDerivAt f (f' x) x)
    (d' : ∀ x, 0 < x → HasDerivAt f' (f'' x) x)
    (lower : ∀ x, l ≤ x → 0 ≤ f'' x+k) :
    f (lerp t l r) ≤ lerp t (f l) (f r)+k*(r-l)^2/8 := by
  let g := fun x => f x + (k/2)*x^2
  let g' := fun x => f' x + k*x
  let g'' := fun x => f'' x + k
  have a : ∀ x ∈ Icc l r, HasDerivAt g (g' x) x := by
    intro x h
    have H := (d x (lp.trans_le h.1)).add ((hasDerivAt_pow 2 x).const_mul (k/2))
    simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one] at H
    rw [show k/2*(2*x)=k*x by ring] at H
    exact H
  have b : ∀ x ∈ Icc l r, HasDerivAt g' (g'' x) x := by
    intro x h
    have H := (d' x (lp.trans_le h.1)).add ((hasDerivAt_id' x).const_mul k)
    rw [mul_one] at H
    exact H
  have conv : ConvexOn ℝ (Icc l r) g :=
    convexOn_of_hasDerivWithinAt2_nonneg (f':=g') (f'':=g'') (convex_Icc l r)
      (fun x hx => (a x hx).continuousAt.continuousWithinAt)
      (fun x hx => (a x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx => (b x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx => lower x (interior_subset hx).1)
  have w : g (lerp t l r) ≤ lerp t (g l) (g r) :=
    conv.2 (left_mem_Icc.mpr lr) (right_mem_Icc.mpr lr) (sub_nonneg.mpr t1) t0 (by ring)
  have h := mul_nonneg (mul_nonneg kp (sq_nonneg (r-l))) (sq_nonneg (2*t-1))
  simp only [g,lerp] at w ⊢
  linarith only [w,h]

theorem lerp_eq {l r t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (lr : l ≤ r) :
    l ≤ lerp t l r ∧ lerp t l r ≤ r := by
  unfold lerp
  constructor <;> linarith [mul_nonneg t0 (sub_nonneg.mpr lr),
    mul_nonneg (sub_nonneg.mpr t1) (sub_nonneg.mpr lr)]

theorem log_chord {l r t : ℝ} (lp : 0 < l) (lr : l ≤ r) (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    log (lerp t l r) ≤ lerp t (log l) (log r)+(1/l^2)*(r-l)^2/8 := by
  apply chord lp lr t0 t1 (by positivity) _ (fun x => 1/x) (fun x => -(1/x^2))
  · intro x xp
    simpa [one_div] using hasDerivAt_log xp.ne'
  · intro x xp
    simpa [neg_div,one_div] using! (hasDerivAt_id' x).inv xp.ne'
  · intro x hx
    have := one_div_le_one_div_of_le (by positivity : 0 < l^2)
      (pow_le_pow_left₀ lp.le hx 2)
    linarith

theorem exp_piece {a b c u v t e : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1)
    (le : a ≤ lerp t b c+e) :
    exp a / exp (lerp t u v+e) ≤ lerp t (exp b/exp u) (exp c/exp v) := by
  rw [← exp_sub,← exp_sub,← exp_sub]
  apply le_trans _ (exp_chord t0 t1 _ _)
  rw [exp_le_exp]
  unfold lerp at *
  linarith

#print axioms chord
end
end Aloha.Normal
