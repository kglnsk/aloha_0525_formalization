import OtherCases
namespace Aloha.TestProof
open Aloha.Tests Bern Bern.Expr Price
noncomputable section

variable {g : Panel} {t v w : ℝ} {e : Expr}

theorem Location.z2 (p : Location g t w v) :
    Scalar.Z2 (prof g t).a w (full g t) (prof g t) ≤ eval t v (Z g) := by
  have le : cash g t ≤ full g t := p.cashBound
  have r : short g = true ↔ (prof g t).a ≤ 13/20 := by
    refine ⟨?_,p.closed⟩
    intro h
    apply p.ar.trans
    have d := (Rat.cast_le (K:=ℝ)).mpr (of_decide_eq_true h)
    simpa [Numeric.send,endR] using d
  simp only [Z,zb,eval_add,eval_sub,eval_mul,eval_div,eval_num,eval_bonus,eval_sigma,
    eval_G0,eval_one,eval_two,eval_aG,eval_ratio,p.dot.1,p.b,eval_h,Rat.cast_add,
    Rat.cast_ofNat,Numeric.cast_psi,Numeric.cast_delta,Numeric.cast_eta,Scalar.Z2,Scalar.extra]
  by_cases q : (prof g t).a ≤ 13/20
  · rw [if_pos q,if_pos (r.mpr q),eval_four]
    linarith only [le]
  · rw [if_neg q,if_neg (mt r.mp q),eval_two]
    linarith only [le]

theorem Location.innerBound (p : Location g t w v) :
    Scalar.Zin (prof g t).a w (full g t) (prof g t) ≤ eval t v (inner g) := by
  have le : cash g t ≤ full g t := p.cashBound
  have r : 0 ≤ TwoClasses.R1 ((prof g t).a-w) := by
    have := p.cn
    unfold TwoClasses.R1
    positivity
  have c := mul_le_mul_of_nonneg_right le r
  simp only [inner,zc,eval_mul,eval_add,eval_sub,eval_div,eval_num,eval_pow,eval_sigma,p.c,
    eval_h,eval_ratio,eval_aG,p.dot.2,Rat.cast_div,Rat.cast_ofNat,Scalar.Zin,TwoClasses.Zin,
    TwoClasses.R1] at c ⊢
  linarith only [c,p.z2,mul_le_mul_of_nonneg_right le p.cn,
    mul_le_mul_of_nonneg_right (allotLower p.toInPanel v) p.cn]

theorem Location.outerBound (p : Location g t w v) :
    Scalar.Zout (prof g t).a w (full g t) (prof g t) ≤ eval t v (outer g) := by
  have le : cash g t ≤ full g t := p.cashBound
  have r : 0 ≤ TwoClasses.R0 ((prof g t).a-w) := by
    have := p.cn
    unfold TwoClasses.R0
    positivity
  have c := mul_le_mul_of_nonneg_right le r
  simp only [outer,eval_mul,eval_add,eval_sub,eval_div,eval_num,eval_pow,eval_G1,p.c,
    eval_h,eval_B,Rat.cast_div,Rat.cast_ofNat,Scalar.Zout,TwoClasses.Zout,TwoClasses.R0] at c ⊢
  linarith only [c,p.z2,mul_le_mul_of_nonneg_right le p.cn,
    mul_le_mul_of_nonneg_right (cap_step p.toInPanel) p.cn]

theorem Location.merge (p : Location g t w v) {u z : Expr} {i j : ℝ}
    (l : i ≤ eval t v u) (r : j ≤ eval t v z) (q : OK t v (comb g u z)) :
    w*i+((prof g t).a-w)^2/4*j ≤ 0 := by
  simp only [OK,comb,eval_add,eval_mul,eval_div,eval_pow,Rat.cast_ofNat,p.b,p.c] at q
  linarith only [q,mul_le_mul_of_nonneg_left l p.bn,
    mul_le_mul_of_nonneg_left r (sq_nonneg ((prof g t).a-w))]

theorem Selected.both (p : Selected g t w v e) :
    w*Scalar.Iin (prof g t).a w (full g t) (prof g t)+((prof g t).a-w)^2/4*
      max (Scalar.Zin (prof g t).a w (full g t) (prof g t))
        (Scalar.Zout (prof g t).a w (full g t) (prof g t)) ≤ 0 := by
  rw [mul_max_of_nonneg _ _ (by positivity : 0 ≤ ((prof g t).a-w)^2/4),add_max,max_le_iff]
  rcases p.insideChoice with i|i
  · exact ⟨p.merge i p.innerBound p.cases.i0,p.merge i p.outerBound p.cases.o0⟩
  · exact ⟨p.merge i p.innerBound p.cases.i1,p.merge i p.outerBound p.cases.o1⟩

theorem mixedPanel (p : Chosen g t) (bn : 0 ≤ w) (ba : w ≤ (prof g t).a) :
    Scalar.Mixed (prof g t).a w (full g t) (prof g t) := by
  have l : Location g t w (((prof g t).a-w)/(prof g t).a) := ⟨p,bn,ba,rfl⟩
  obtain ⟨e,q⟩ := chooseBirth l
  exact ⟨q.hit,q.survivor,q.deposit,q.past,q.outside,q.inside,q.both⟩

theorem panel (p : Chosen g t) : Scalar.Tests (prof g t).a (prof g t) :=
  ⟨truePrices p,freePanel p,fun _ => mixedPanel p⟩

theorem interior {a : ℝ} (l : 1/20000 ≤ a) (r : a ≤ 7) :
    ∃ n, Pricing.Selected a n ∧ Scalar.Tests a n := by
  obtain ⟨g,t,p,h⟩ := choose l r
  have u := panel p
  rw [h] at u
  exact ⟨prof g t,.inr (.inr ⟨g.1.n,g.2.n,t,Normal.gapNodes (x:=g.1) (y:=g.2) p.mem,
    p.t0,p.t1,rfl,h⟩),u⟩

#print axioms mixedPanel
#print axioms interior
end
end Aloha.TestProof
