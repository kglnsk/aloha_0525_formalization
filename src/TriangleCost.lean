import TriangleMass

/-! Total cost of triangles. No division by the cutoff length l is required. -/
namespace Aloha.Groups
open Price Finset
noncomputable section

theorem cubeCut {c l : ℝ} (hc : 0 ≤ c) (hl : 0 ≤ l) (l1 : l ≤ 1) (u : c ≤ 9*l/10) :
    c^3 ≤ 73*l/100 := by
  have sq : l^2 ≤ 1 := by nlinarith
  have h := mul_le_mul_of_nonneg_left sq hl
  have := pow_le_pow_left₀ hc u 3
  linarith

theorem gapCut {b c l : ℝ} (hl : 0 ≤ l) (lb : l ≤ b+c) :
    l*(9*l/20-c/2) ≤ 5*b^2/4 := by
  have := mul_nonneg hl (sub_nonneg.mpr lb)
  linarith [sq_nonneg (5*b-l)]

theorem triangleScalar {b c l h : ℝ}
    (hc : 0 ≤ c) (hl : 0 ≤ l) (l1 : l ≤ 1) (lb : l ≤ b+c)
    (_hh : 0 ≤ h) (hm : h ≤ M) :
    h * max (9*l/20-c/2) 0 * (c/3)^3 ≤ 73*M*b^2/2160 ∧
    73*M*b^2/2160 ≤ beta'*b^2/2 := by
  have m : 0 ≤ M := by norm_num [M]
  constructor
  · by_cases pos : 0 ≤ 9*l/20-c/2
    · rw [max_eq_left pos]
      have cube := cubeCut hc hl l1 (by linarith)
      have cut := gapCut hl lb
      calc
        _ ≤ M*(9*l/20-c/2)*(c/3)^3 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm pos) (by positivity)
        _ ≤ M*(9*l/20-c/2)*(73*l/100/27) := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg m pos)
          linarith
        _ ≤ 73*M*b^2/2160 := by
          have := mul_le_mul_of_nonneg_left cut m
          linarith
    · rw [max_eq_right (le_of_not_ge pos),mul_zero,zero_mul]
      positivity
  · have a : 73*M ≤ 1080*beta' := by norm_num [M,beta',beta,J,xi,delta]
    have := mul_le_mul_of_nonneg_right a (sq_nonneg b)
    linarith

/-- Cost of all triangles in one exterior. The two volume hypotheses are
the edge-volume product bound and the deletion-count extension bound.
The price condition applies to the triangle branch. -/
theorem triangleCost {G : Type} (K : Finset (Face G)) (tri : ∀ F ∈ K, Triangle F)
    (S : Face G) (w : Edge G → ℝ) (nn : ∀ e, 0 ≤ w e) (sup : Supported S w)
    (b c h G1 V3 V4 : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (total : ∑ e ∈ S, w e ≤ c) (nonneg : 0 ≤ V3)
    (products : V3 ≤ mass K w) (extension : c * V3 ≤ 2*V4)
    (hh : 0 ≤ h) (hm : h ≤ M) (price : beta + 3*G1/2 ≤ h*(1+9/20*min (b+c) 1)) :
    (beta+3*G1/2-h)*V3 - h*V4 ≤ beta'*b^2/2 := by
  let l := min (b+c) 1
  have hl : 0 ≤ l := le_min (add_nonneg hb hc) (by norm_num)
  have scalar := triangleScalar hc hl (min_le_right _ _) (min_le_left _ _) hh hm
  have mass0 : 0 ≤ ∑ e ∈ S, w e := sum_nonneg (fun e _ => nn e)
  have vol := products.trans ((triangleMass K tri S w nn sup).trans
    (pow_le_pow_left₀ (by positivity) (show (∑ e ∈ S, w e)/3 ≤ c/3 by linarith) 3))
  change beta+3*G1/2 ≤ h*(1+9/20*l) at price
  have cap := mul_le_mul_of_nonneg_right price nonneg
  have ext := mul_le_mul_of_nonneg_left extension hh
  calc
    _ ≤ h*(9*l/20-c/2)*V3 := by linarith
    _ ≤ h*max (9*l/20-c/2) 0*(c/3)^3 := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left (le_max_left _ _) hh)
        vol nonneg (mul_nonneg hh (le_max_right _ _))
    _ ≤ _ := scalar.1.trans scalar.2

#print axioms triangleScalar
#print axioms triangleCost
end
end Aloha.Groups
