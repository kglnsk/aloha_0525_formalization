import ScalarModel
namespace Aloha.Scalar
open Price Finset
noncomputable section

variable {a h v : ℝ} {n : Pricing.Profile}

theorem hn_le (a h : ℝ) (k : ℕ) : hn a h k ≤ h := by
  apply sub_le_self
  split
  · exact betaPos.le.trans (initial_range a).1
  · exact le_rfl

theorem geometric_nn (vn : 0 ≤ v) (k : ℕ) : 0 ≤ geometric v k :=
  sum_nonneg (by intro _ _; positivity)

theorem geometric_bound (vn : 0 ≤ v) (vu : v ≤ 1) (k : ℕ) : geometric v k ≤ k := by
  have r := sum_le_card_nsmul (range k) (fun i => v^i) 1
    (fun i _ => pow_le_one₀ vn vu)
  simpa [geometric] using r

theorem free_nn (an : 0 ≤ a) (p : Prices a h n) (k : ℕ) : 0 ≤ freeTerm a h k :=
  div_nonneg (mul_nonneg (p.hn_nonneg _) (by positivity)) (by positivity)

theorem essential_nn (an : 0 ≤ a) (p : Prices a h n) (vn : 0 ≤ v) (k : ℕ) :
    0 ≤ essentialTerm a h v k :=
  mul_nonneg (div_nonneg (mul_nonneg (p.hn_nonneg _) (by positivity)) (by positivity))
    (geometric_nn vn _)

theorem free_summable (an : 0 ≤ a) (p : Prices a h n) : Summable (freeTerm a h) := by
  have z := (summable_nat_add_iff 2).mpr (Volume.expSeries a).summable
  apply Summable.of_nonneg_of_le (free_nn an p) _ (z.mul_left h)
  intro k
  unfold freeTerm
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hn_le _ _ _) (by positivity))
    (by positivity)

theorem essential_summable (an : 0 ≤ a) (p : Prices a h n) (vn : 0 ≤ v) (vu : v ≤ 1) :
    Summable (essentialTerm a h v) := by
  have z := (summable_nat_add_iff 1).mpr (Volume.expSeries a).summable
  apply Summable.of_nonneg_of_le (essential_nn an p vn) _ (z.mul_left h)
  intro k
  unfold essentialTerm
  have hp := p.hn_nonneg (k+2)
  apply (mul_le_mul_of_nonneg_left (geometric_bound vn vu (k+2)) (by positivity)).trans
  rw [Nat.factorial_succ (k+1),Nat.cast_mul]
  have np := Nat.factorial_pos (k+1)
  have f : (0:ℝ) < ((k+1).factorial:ℝ) := by positivity
  have e : (0:ℝ) < ((k+2:ℕ):ℝ) := by positivity
  field_simp
  rw [mul_comm _ h]
  exact mul_le_mul_of_nonneg_right (hn_le _ _ _) (by positivity)

theorem tailBound {a b h : ℝ} (an : 0 ≤ a) (p : Prices a h n) (_bn : 0 ≤ b) (ba : b ≤ a) :
    0 ≤ ∑' k, essentialTerm a h ((a-b)/a) k :=
  tsum_nonneg (essential_nn an p (div_nonneg (sub_nonneg.mpr ba) an))

end
end Aloha.Scalar
