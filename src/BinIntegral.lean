import RoundClocks

/-! No continuous product-space limit is needed. The correction for
rounding clocks is exp(-D*T/n), and this tends to one. -/
namespace Aloha.Clock
open Real Normal Finset
noncomputable section

variable {a D : ℝ} {n : ℕ}

theorem one_bin (ap : 0 < a) (dp : 0 < D) (u h : ℝ) :
    a/D*exp (-D*h)*(exp (-D*u)-exp (-D*(u+h))) ≤
      (exp (-a*u)-exp (-a*(u+h)))*exp (-(D-a)*(u+h)) := by
  have r : exp (-a*u)-exp (-a*(u+h)) = exp (-a*(u+h))*(exp (a*h)-1) := by
    rw [mul_sub,mul_one,← exp_add,show -a*(u+h)+a*h = -a*u by ring]
  have s : exp (-D*h)*(exp (-D*u)-exp (-D*(u+h))) =
      exp (-D*(u+h))*(1-exp (-D*h)) := by
    rw [mul_sub,mul_sub,mul_one,← exp_add,show -D*h + -D*u = -D*(u+h) by ring,mul_comm (exp (-D*h))]
  have e : exp (-a*(u+h))*exp (-(D-a)*(u+h)) = exp (-D*(u+h)) := by
    rw [← exp_add]; congr 1; ring
  rw [r,mul_assoc,s,show exp (-a*(u+h))*(exp (a*h)-1)*exp (-(D-a)*(u+h)) =
    exp (-a*(u+h))*exp (-(D-a)*(u+h))*(exp (a*h)-1) by ring,e,
    mul_left_comm (a/D)]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  apply le_trans (b:=a*h)
  · rw [div_mul_eq_mul_div, div_le_iff₀ dp]
    linarith only [mul_le_mul_of_nonneg_left (add_one_le_exp (-D*h)) ap.le]
  linarith only [add_one_le_exp (a*h)]

theorem weighted (ap : 0 < a) (dp : 0 < D) (hn : 0 < n) :
    a * exp (-D*step a n) * duration D (clock a) ≤
      ∑ k : Fin n, bin a n k.val*exp (-(D-a)*atEnd a n (k.val+1)) := by
  let f := fun k => exp (-D*atEnd a n k)
  have h : ∀ i, a/D*exp (-D*step a n)*(f i-f (i+1)) ≤
      bin a n i*exp (-(D-a)*atEnd a n (i+1)) := by
    intro i
    unfold f bin
    rw [increment]
    exact one_bin ap dp _ _
  have s := sum_le_sum (s:=range n) (fun i _ => h i)
  rw [← mul_sum,sum_range_sub' f] at s
  rw [Fin.sum_univ_eq_sum_range
    (fun k => bin a n k * exp (-(D-a)*atEnd a n (k+1)))]
  apply le_trans _ s
  unfold f
  rw [start,last a hn,mul_zero,exp_zero,dur_eq dp]
  exact le_of_eq (by ring)

#print axioms weighted
end
end Aloha.Clock
