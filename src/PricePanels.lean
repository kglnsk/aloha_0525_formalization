import StepBounds
namespace Aloha.TestProof
open Aloha.Tests Bern Bern.Expr Price Normal Aloha.Matrix
noncomputable section

variable {g : Panel} {t : ℝ}

set_option maxHeartbeats 1200000 in
theorem panelPrices (p : Chosen g t) : Scalar.Prices (prof g t).a (cash g t) (prof g t) := by
  have H := (parts p.mem p.t0 p.t1 le_rfl zero_le_one).1
  simp only [All,controls,List.forall_mem_append,List.forall_mem_cons] at H
  obtain ⟨⟨⟨⟨_,j,k,w,s,u,old,tr,cl,cr,_⟩,s0⟩,s1⟩,fin⟩ := H
  have v := p.verified.basic
  have cn := p.cash_nonneg
  have ap := p.ap
  have z0 := slopeProof (v:=0) (u:=field g Numeric.Node.C0) (d:=field g Numeric.Node.ad)
    p.toInPanel v.C0_nn (v.overlap.trans (mul_le_mul_of_nonneg_right
      (min_le_right _ _) (sub_nonneg.mpr Shape.rq.le))) s0
  have z1 := slopeProof (v:=0) (u:=field g Numeric.Node.c) (d:=field g Numeric.Node.ads)
    p.toInPanel v.c_nn (v.overlap.trans (mul_le_mul_of_nonneg_right
      (min_le_left _ _) (sub_nonneg.mpr Shape.rq.le))) s1
  simp only [OK,eval_sub,eval_add,eval_mul,eval_num,eval_h,eval_G1,eval_C1,eval_bonus,eval_sigma,
    eval_F1,eval_F0,eval_length,eval_div,eval_affine,eval_one,eval_two,eval_B,Numeric.cast_beta,
    Numeric.cast_cfree,Numeric.cast_cap,Numeric.cast_eta,Numeric.cast_lamR,Numeric.cast_delta,
    Numeric.cast_zeta,Numeric.cast_W,Numeric.cast_nu,Rat.cast_mul,Rat.cast_add,Rat.cast_min,
    Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,sub_nonpos] at j k w s u old tr cl cr
  obtain ⟨c1,c2,c3⟩ := p.pointPrices
  refine ⟨p.verified,z0,z1,?_,?_,c2,c3,j,?_,?_,?_,?_,?_,?_,?_⟩
  · linarith only [s]
  · exact (add_le_add_left (cap_step p.toInPanel) _).trans c1
  · linarith only [k]
  · linarith only [w]
  · rw [← minLinear p.toInPanel]
    unfold ell endR
    linarith only [u]
  · unfold Scalar.extra
    split
    · rename_i h
      rw [if_pos (p.closed h)] at fin
      have l := fin _ List.mem_cons_self
      simp only [OK,eval_sub,eval_add,eval_mul,eval_num,eval_mix,eval_sigma,eval_length,
        Numeric.cast_rho,Numeric.cast_delta] at l
      linarith only [l]
    · simpa using v.mix_a
  · unfold Scalar.F1p
    linarith only [tr]
  · apply old.trans
    apply mul_le_mul_of_nonneg_left _ cn
    unfold Volume.polynomial
    linarith only [(tangentBounds p.toInPanel 0 2).2,(tangentBounds p.toInPanel 0 3).2]
  · intro y yn ya
    obtain ⟨st,et⟩ := expBounds p.toInPanel 0
    rw [freeCost] at cr
    apply Volume.endpoints _ _ _ _ _ _ _ _ yn ya cn st et _ cr
    exact (add_le_add_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (cap_step p.toInPanel) ap.le)
        (by norm_num : (0:ℝ) ≤ 3)) _).trans cl

theorem prices_mono {a h h' : ℝ} {n : Pricing.Profile} (a0 : 0 ≤ a)
    (p : Scalar.Prices a h n) (le : h ≤ h') : Scalar.Prices a h' n := by
  refine ⟨p.verified,p.slope0,p.slopeS,p.special,p.cap1.trans le,p.cap2.trans le,
    p.cap3.trans le,p.cap4.trans le,p.cap5.trans le,p.enhanced,p.core.trans ?_,
    p.short,p.triple.trans ?_,p.old.trans ?_,?_⟩
  · exact mul_le_mul_of_nonneg_right le (by positivity)
  · linarith
  · exact mul_le_mul_of_nonneg_right le (by unfold Volume.polynomial; positivity)
  · intro s sn sa
    exact (p.exp s sn sa).trans (mul_le_mul_of_nonneg_right le (Real.exp_pos _).le)

theorem truePrices (p : Chosen g t) :
    Scalar.Prices (prof g t).a (Scalar.budget (prof g t).a (prof g t)) (prof g t) :=
  prices_mono p.ap.le (panelPrices p) p.cashBound

#print axioms truePrices
end
end Aloha.TestProof
