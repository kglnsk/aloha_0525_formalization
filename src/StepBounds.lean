import PointBounds
namespace Aloha.TestProof
open Aloha.Tests Bern Bern.Expr Price Normal Aloha.Matrix
noncomputable section

variable {g : Panel} {t : ℝ}

theorem topLimit {u : ℚ} (p : 0 < (u:ℝ)) :
    0 ≤ (Numeric.stepAt u:ℝ) ∧ (Numeric.stepAt u:ℝ) ≤ 1 := by
  rw [Numeric.stepAt,Rat.cast_min,Rat.cast_mul]
  have z : 0 < (Numeric.slope:ℝ) := by norm_num [Numeric.slope]
  exact ⟨le_min (by norm_num [Numeric.top]) (by positivity),
    (min_le_left _ _).trans (by norm_num [Numeric.top])⟩

theorem expBounds (p : InPanel g t) (v : ℝ) :
    eval t v (step g) ≤ 1 ∧ eval t v (expStep g) ≤ Real.exp (eval t v (step g)) := by
  obtain ⟨a,b⟩ := topLimit (u:=left g) p.lp
  obtain ⟨c,d⟩ := topLimit (u:=right g) (p.lp.trans p.lr)
  have un : 0 ≤ eval t v (step g) := lerp_nonneg p.t0 p.t1 a c
  have up : eval t v (step g) ≤ 1 := by
    have H := lerp_mono p.t0 p.t1 b d
    rwa [show lerp t 1 1 = 1 by unfold lerp; ring] at H
  have mid : (stepMid g:ℝ) = ((Numeric.stepAt (left g):ℝ)+Numeric.stepAt (right g))/2 := by
    simp [stepMid]
  have le : (stepMid g:ℝ) ≤ 1 := by linarith
  have range : ExpBox.rangeOK (stepMid g) = true := by
    apply decide_eq_true
    constructor
    · apply (Rat.cast_le (K:=ℝ)).mp; push_cast; linarith
    · apply (Rat.cast_le (K:=ℝ)).mp; push_cast; linarith
  refine ⟨up,?_⟩
  simp only [expStep,eval_mul,eval_num,eval_sub,eval_add,eval_one]
  exact Volume.expTangent _ _ _ (ExpBox.enclosure range).2.1 (by linarith)

theorem slopeProof {u d : Expr} {v : ℝ} (p : InPanel g t)
    (cn : 0 ≤ eval t v u) (cover : 2*solo*rad ≤ eval t v u*(cap-rad))
    (ok : All t v (slopes g u d)) :
    Shape.Slope (eval t v u) (Scalar.F0 (prof g t)) (eval t v d/(prof g t).a) := by
  simp only [All,slopes,List.forall_mem_cons,OK,eval_sub,eval_num,eval_mul,eval_add,eval_F0,
    eval_length,Rat.cast_ofNat,Rat.cast_mul,Rat.cast_div,Numeric.cast_solo,Numeric.cast_rad,
    Numeric.cast_cap,sub_nonpos] at ok
  have ap := p.ap
  rcases ok with ⟨a,b,c,_⟩
  refine ⟨cn,cover,?_,?_,?_⟩
  · rw [← mul_div_assoc,div_le_iff₀ ap]
    linarith
  · rw [← mul_div_assoc,div_le_iff₀ ap]
    linarith
  · rw [← mul_div_assoc,div_le_iff₀ ap]
    linarith

theorem minLinear (p : InPanel g t) :
    lerp t (min (ell g) 1) (min (endR g) 1) = min (prof g t).a 1 := by
  have c := p.cut (q:=1) (by decide +kernel)
  rw [Rat.cast_one] at c
  rcases c with x|x
  · rw [min_eq_right x,min_eq_right (x.trans p.lr.le),min_eq_right (x.trans p.la)]
    unfold lerp
    ring
  · rw [min_eq_left (p.lr.le.trans x),min_eq_left x,min_eq_left (p.ar.trans x)]
    rfl

theorem freeCost (n : Pricing.Profile) : Scalar.F1 n + nu = Scalar.F1p n := by
  unfold Scalar.F1 Scalar.F1p cold cfree nu
  ring

theorem cap_step (p : InPanel g t) : upper (prof g t).a ≤ upper (endR g) :=
  upper_mono p.ar

end
end Aloha.TestProof
