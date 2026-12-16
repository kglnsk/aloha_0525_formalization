import BirthCases

/-! Hit, survivor and past-partner branches of the first line of (I). -/
namespace Aloha.TestProof
open Aloha.Tests Bern Bern.Expr Price Shape
noncomputable section

variable {g : Panel} {t v w : ℝ} {e : Expr}

theorem Location.candidateCap (p : Location g t w v) {f d u : Expr}
    (h : ∀ j ∈ discount g d u, OK t v (f+j)) :
    eval t v f + candidate (Scalar.F0 (prof g t)) (eval t v d) (eval t v u) w ≤ 0 := by
  simp only [discount,List.forall_mem_cons,OK,eval_add,eval_sub,eval_mul,eval_num,eval_div,
    eval_one,eval_F0,p.b,Rat.cast_div,Rat.cast_sub,Rat.cast_mul,Rat.cast_one,Rat.cast_ofNat,
    Numeric.cast_cap,Numeric.cast_solo,Numeric.cast_rad] at h
  obtain ⟨l,m,r,_⟩ := h
  have B : eval t v f + eval t v d ≤ min (near (eval t v u) w)
      (min (middle (eval t v u) w) (far (Scalar.F0 (prof g t)) w)) := by
    refine le_min ?_ (le_min ?_ ?_)
    · unfold near
      linarith
    · unfold middle p0 rebate
      have Q := cp
      field_simp at m ⊢
      linarith only [m]
    · unfold far rebate
      rw [zero_div,add_zero,mul_one]
      linarith
  unfold candidate
  linarith only [B]

theorem Selected.hit (p : Selected g t w v e) :
    Scalar.I0 (prof g t).a w (full g t) (prof g t) + (prof g t).gs +
      Pricing.hit0 (prof g t).a (prof g t) w + ((prof g t).a-w)*((prof g t).d1+eta) ≤ 0 := by
  have h := p.cases.hit
  simp only [hits,List.forall_mem_cons,List.forall_mem_append] at h
  obtain ⟨z,l,r⟩ := h
  have u := p.candidateCap l
  have k := p.candidateCap r
  let f := one g e + field g Numeric.Node.gs + c g*(field g Numeric.Node.d1+num Numeric.eta)
  have pay : Pricing.hit0 (prof g t).a (prof g t) w ≤ -eval t v f := by
    unfold Pricing.hit0 Shape.hit
    refine max_le ?_ (max_le ?_ ?_)
    · change OK t v (f+0) at z
      simp only [OK,eval_add,eval_zero] at z
      linarith
    · simp only [eval_add,eval_mul,eval_sub,eval_one,eval_ratio,p.frac,eval_d0,eval_ad,eval_C0,
        Scalar.F0] at u
      rw [le_neg_iff_add_nonpos_right]
      rwa [add_comm]
    · simp only [eval_add,eval_mul,eval_sub,eval_one,eval_ratio,p.frac,eval_ds,eval_ads,eval_c,eval_ac,
        Scalar.F0] at k
      rw [le_neg_iff_add_nonpos_right]
      rwa [add_comm]
  simp only [f,eval_add,eval_mul,p.c,eval_gs,eval_d1,eval_num,Numeric.cast_eta] at pay
  linarith only [pay,p.score]

theorem Selected.survivor (p : Selected g t w v e) :
    Scalar.I0 (prof g t).a w (full g t) (prof g t) + survivorRate w +
      ((prof g t).a-w)*(solo+eta) ≤ 0 := by
  have x := p.cases.before
  have y := p.cases.after
  simp only [OK,residual,eval_mul,eval_num,eval_add,eval_sub,Rat.cast_add,Numeric.cast_solo,
    Numeric.cast_rad,Numeric.cast_eta,p.b,p.c] at x y
  unfold survivorRate Shape.survivor
  rcases le_total w rad with h|h
  · rw [max_eq_right (sub_nonpos.mpr h),mul_zero,zero_div]
    linarith only [x,p.score]
  · have u := rp.trans_le h
    rw [max_eq_left (sub_nonneg.mpr h)]
    field_simp
    linarith only [y,mul_le_mul_of_nonneg_left p.score u.le]

theorem Selected.past (p : Selected g t w v e) :
    Scalar.I0 (prof g t).a w (full g t) (prof g t) + psi-eta-beta*w/2+
      ((prof g t).a-w)*Scalar.Ypast (prof g t).a (prof g t) ≤ 0 := by
  have x := p.cases.past1
  have y := p.cases.past2
  have z := p.cases.past3
  simp only [OK,dead,eval_mul,eval_num,eval_add,eval_sub,eval_div,eval_G1,p.b,p.c,eval_length,
    Rat.cast_sub,Rat.cast_add,Rat.cast_div,Rat.cast_ofNat,Numeric.cast_lamR,Numeric.cast_win,
    Numeric.cast_delta,Numeric.cast_beta,Numeric.cast_gamma,Numeric.cast_eta,Numeric.cast_psi] at x y z
  unfold Scalar.Ypast
  rw [mul_max_of_nonneg _ _ p.cn,mul_max_of_nonneg _ _ p.cn]
  rw [add_max,add_max,max_le_iff,max_le_iff]
  exact ⟨by linarith only [p.score,x],by linarith only [p.score,y],by linarith only [p.score,z]⟩

end
end Aloha.TestProof
