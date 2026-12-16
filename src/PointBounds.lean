import PowerBounds
namespace Aloha.TestProof
open Aloha.Tests Bern.Expr Price Normal Aloha.Matrix
noncomputable section

theorem upper_mono {l r : ℝ} (lr : l ≤ r) : upper l ≤ upper r := by
  unfold upper
  split_ifs <;> first | exact le_rfl | linarith [nupos]

theorem pointPrice {l r : ℚ} {u : Numeric.Row} (p : Numeric.pointTest l r u = true) :
    upper r + (u.n.G1:ℝ)/2 ≤ (Numeric.budget l r u:ℝ) ∧
    beta+(u.n.G1:ℝ) ≤ (Numeric.budget l r u:ℝ) ∧
    2*(delta+eta)-psi-2*J ≤ (Numeric.budget l r u:ℝ) := by
  obtain ⟨a,b,c⟩ := of_decide_eq_true p
  have t := (Rat.cast_le (K:=ℝ)).mpr a
  have e : (Numeric.feeMax r:ℝ) = upper r := by
    simp only [Numeric.feeMax,Numeric.castIf,upper,Rat.cast_add,
      Numeric.cast_beta,Numeric.cast_mu,Numeric.cast_nu,Rat.cast_zero]
    have w : (Numeric.L2 < r) ↔ L2 < (r:ℝ) := by rw [← Numeric.cast_L2,Rat.cast_lt]
    by_cases h : Numeric.L2 < r
    · rw [if_pos h,if_pos (w.mp h)]
    · rw [if_neg h,if_neg (mt w.mpr h)]
  refine ⟨?_,?_,?_⟩
  · simpa only [Rat.cast_add,Rat.cast_div,Rat.cast_ofNat,e] using t
  · simpa only [Rat.cast_add,Numeric.cast_beta] using (Rat.cast_le (K:=ℝ)).mpr b
  · simpa only [Rat.cast_mul,Rat.cast_sub,Rat.cast_ofNat,Rat.cast_add,Numeric.cast_delta,
      Numeric.cast_eta,Numeric.cast_psi,Numeric.cast_J] using (Rat.cast_le (K:=ℝ)).mpr c

variable {g : Panel} {t : ℝ}

theorem InPanel.pointPrices (p : InPanel g t) :
    upper (endR g) + (prof g t).G1/2 ≤ cash g t ∧
    beta+(prof g t).G1 ≤ cash g t ∧ 2*(delta+eta)-psi-2*J ≤ cash g t := by
  obtain ⟨q,r⟩ := Numeric.pointChecked (x:=g.1) (y:=g.2) p.mem
  obtain ⟨al,bl,cl⟩ := pointPrice q
  obtain ⟨ar,br,cr⟩ := pointPrice r
  have a := lerp_mono p.t0 p.t1 al ar
  have b := lerp_mono p.t0 p.t1 bl br
  have c := lerp_mono p.t0 p.t1 cl cr
  have d : (prof g t).G1 = lerp t g.1.n.G1 g.2.n.G1 := rfl
  change upper (g.2.n.a:ℝ) + (prof g t).G1/2 ≤ _ ∧ _
  rw [d]
  simp only [cash,available,lerp] at a b c ⊢
  exact ⟨by linarith only [a],by linarith only [b],by linarith only [c]⟩

theorem InPanel.cash_nonneg (p : InPanel g t) : 0 ≤ cash g t :=
  (add_nonneg betaPos.le p.verified.basic.G1_nn).trans p.pointPrices.2.1

theorem InPanel.upper_cash (p : InPanel g t) : upper (prof g t).a ≤ cash g t :=
  (upper_mono p.ar).trans ((le_add_of_nonneg_right
    (div_nonneg p.verified.basic.G1_nn (by norm_num))).trans p.pointPrices.1)

theorem InPanel.allotBound (p : InPanel g t) (v : ℝ) :
    eval t v (allot g) ≤ cash g t := by
  have h := (parts p.mem p.t0 p.t1 le_rfl zero_le_one).1
  have s : OK t 0 (allot g-Tests.h g) := h _ (by simp [controls])
  have e : eval t v (allot g) = eval t 0 (allot g) := by
    simp only [allot]
    split_ifs <;> simp
  rw [e]
  simpa only [OK,eval_sub,eval_h,sub_nonpos] using s

end
end Aloha.TestProof
