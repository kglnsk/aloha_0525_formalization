import CrossShape

/-! Cancel the two inverse lengths and split the area. Null supports
are handled before cancellation, including when both supports vanish. -/
namespace Aloha.Bridge
open Geometry Finset Price Pricing
open scoped Classical
noncomputable section

variable {K : Type} [Fintype K] (C : Bridge K) {w : K → ℝ} (a : ℝ) (n : Profile)

theorem rect_area (w : K → ℝ) (S T : Finset K) (c : ℝ) :
    (∑ k, w k * ∑ l, w l * rect S T c k l) = 2*c*len w S*len w T := by
  simp only [rect,mul_add,sum_add_distrib,area_all,area_const]
  ring

theorem source_area (wn : 0 ≤ w) :
    (∑ k, w k * ∑ l, w l * C.source w a n k l) ≤ C.chi w a n * len w C.U * len w C.V := by
  rw [source,rect_area,coefficient]
  have z := mul_nonneg (mul_nonneg (C.chi_nn w a n) (len_nn wn C.U)) (len_nn wn C.V)
  by_cases x : len w C.X = 0
  · simpa [x] using z
  by_cases y : len w C.Y = 0
  · simpa [y] using z
  exact le_of_eq (by field_simp)

theorem target_area (w : K → ℝ) :
    (∑ k, w k * ∑ l, w l * C.target w a n k l) = C.chi w a n * len w C.left * len w C.right := by
  rw [target,rect_area]
  ring

theorem single_area (w : K → ℝ) :
    (∑ k, w k * C.single w a n k) =
      if C.busy then C.chi w a n * len w (C.U ∩ C.V) * a else 0 := by
  by_cases h : C.busy
  · simp only [single,h,true_and,if_true,mul_ite,mul_zero,
      ← sum_filter,filter_mem_eq_inter,univ_inter,← sum_mul,len]
    ring
  simp [single,h]

omit [Fintype K] in
theorem split_length (w : K → ℝ) (S T : Finset K) :
    len w S * len w T = len w (S \ T) * len w (T \ S) + len w (S ∩ T) * len w (S ∪ T) := by
  have s := len_parts w S T
  have t := len_parts w T S
  rw [inter_comm T S] at t
  have h : len w (S ∪ T) + len w (S ∩ T) = len w S + len w T := sum_union_inter
  rw [show len w (S ∪ T) = len w S + len w T - len w (S ∩ T) by linarith,s,t]
  ring

theorem areas (wn : 0 ≤ w) (g : len w (C.U ∪ C.V) ≤ a) :
    (∑ k, w k * ∑ l, w l * C.source w a n k l) ≤
      (∑ k, w k * ∑ l, w l * C.target w a n k l) + ∑ k, w k * C.single w a n k := by
  refine (C.source_area a n wn).trans ?_
  rw [target_area,single_area,left,right]
  by_cases h : C.busy
  · simp only [h,if_true]
    rw [mul_assoc,split_length,mul_add,← mul_assoc,← mul_assoc]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left g
      (mul_nonneg (C.chi_nn _ _ _) (len_nn wn _)))
  simp [h]

#print axioms source_area
#print axioms areas
end
end Aloha.Bridge
