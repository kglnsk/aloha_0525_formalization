import FirstCases

/-! The two possible affine prices for Π, and the two pieces of the
positive part in Y₀. All four expressions are checked before selecting
the active pieces. -/
namespace Aloha.TestProof
open Aloha.Tests Bern Bern.Expr Price
noncomputable section

variable {g : Panel} {t v w : ℝ} {e : Expr}

theorem Selected.manyPrice (p : Selected g t w v e) :
    Scalar.I (prof g t).a w (full g t) (prof g t) ≤ eval t v (many g e) := by
  simp only [many,zb,eval_sub,eval_add,eval_mul,eval_div,eval_num,eval_one,eval_ratio,eval_aG,
    eval_G0,p.dot.1,p.b,Numeric.cast_beta,Numeric.cast_eta,Rat.cast_ofNat,Scalar.I]
  linarith only [p.score]

theorem Selected.deposit (p : Selected g t w v e) :
    Scalar.I0 (prof g t).a w (full g t) (prof g t) + (prof g t).gs +
      ((prof g t).a-w)*(Scalar.Pi w+eta) ≤ 0 := by
  have x := p.cases.pi1
  have y := p.cases.pi2
  simp only [OK,eval_mul,eval_sub,eval_add,eval_num,p.c,p.b,eval_gs,Rat.cast_sub,Rat.cast_mul,
    Numeric.cast_mu,Numeric.cast_y0,Numeric.cast_L,Numeric.cast_eta] at x y
  unfold Scalar.Pi
  rcases le_total w y0 with h|h
  · rw [min_eq_left h]
    linarith only [x,p.score]
  · rw [min_eq_right h]
    linarith only [y,p.score]

theorem Selected.outside (p : Selected g t w v e) :
    Scalar.Iout (prof g t).a w (full g t) (prof g t) ≤ 0 := by
  have x := p.cases.out1
  have y := p.cases.out2
  simp only [OK,zc,eval_mul,eval_num,eval_add,eval_sub,eval_div,eval_G1,p.b,p.c,eval_length,
    eval_ratio,eval_aG,p.dot.2,Rat.cast_sub,Rat.cast_mul,Rat.cast_pow,Rat.cast_div,Rat.cast_ofNat,
    Numeric.cast_mu,Numeric.cast_y0,Numeric.cast_L,Numeric.cast_angle] at x y
  unfold Scalar.Iout TwoClasses.Iout Scalar.Y1 Scalar.Pi
  rcases le_total w y0 with h|h
  · rw [min_eq_left h]
    linarith only [x,p.manyPrice]
  · rw [min_eq_right h]
    linarith only [y,p.manyPrice]

def inSimple (a w h : ℝ) (n : Pricing.Profile) :=
  TwoClasses.Iin (Scalar.I a w h n) ((n.G0-Scalar.dotG a n*w)/2+eta)
    (Scalar.dotG a n) w (a-w)

theorem Selected.noDiscount (p : Selected g t w v e) :
    inSimple (prof g t).a w (full g t) (prof g t) ≤ eval t v (baseI g e) := by
  simp only [baseI,zb,zc,eval_mul,eval_num,eval_add,eval_sub,eval_div,eval_G0,p.b,p.c,eval_one,
    eval_ratio,eval_aG,p.dot.1,p.dot.2,Rat.cast_sub,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat,
    Numeric.cast_eta,Numeric.cast_angle,inSimple,TwoClasses.Iin]
  linarith only [p.manyPrice]

theorem Selected.insideChoice (p : Selected g t w v e) :
    Scalar.Iin (prof g t).a w (full g t) (prof g t) ≤ eval t v (baseI g e) ∨
    Scalar.Iin (prof g t).a w (full g t) (prof g t) ≤ eval t v (reduced g e) := by
  unfold Scalar.Iin Scalar.Y0
  rcases le_total (delta-rho-(prof g t).mix-(prof g t).sigma*w) 0 with h|h
  · rw [max_eq_right h,add_zero]
    exact .inl p.noDiscount
  · rw [max_eq_left h]
    right
    have q := p.noDiscount
    simp only [inSimple,TwoClasses.Iin] at q ⊢
    simp only [reduced,eval_add,eval_mul,eval_sub,eval_mix,eval_sigma,p.b,p.c,eval_num,
      Rat.cast_sub,Numeric.cast_delta,Numeric.cast_rho]
    linarith only [q]

theorem Selected.inside (p : Selected g t w v e) :
    Scalar.Iin (prof g t).a w (full g t) (prof g t) ≤ 0 := by
  rcases p.insideChoice with h|h
  · exact h.trans p.cases.basic
  · exact h.trans p.cases.red

end
end Aloha.TestProof
