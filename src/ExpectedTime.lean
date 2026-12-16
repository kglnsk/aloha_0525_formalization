import FirstClearance

/-! The expectation of a nonnegative integer-valued stopping time is
the sum of its tails. In ℝ≥0∞ a divergent series has value infinity. -/
namespace Aloha.Reference.Policy
open MeasureTheory Poisson
open scoped Classical ENNReal
noncomputable section

variable {X : Type} [MeasurableSpace X] (plan : Policy X) (μ : Measure X)

def expectedTime : ℝ≥0∞ := ∑' n, ENNReal.ofReal (plan.survival μ n)

theorem expectedTime_eq : plan.expectedTime μ =
    ∑' n : ℕ, ENNReal.ofReal (Poisson.expect μ
      (fun x => if (n : WithTop ℕ) < plan.clearanceTime μ x then 1 else 0)) := by
  simp only [expectedTime,plan.survival_eq μ]

variable [IsFiniteMeasure μ]

theorem survival_bounds (n : ℕ) : 0 ≤ plan.survival μ n ∧ plan.survival μ n ≤ 1 := by
  have wn : 0 ≤ plan.W μ n := Poisson.Partition.nn _ _
  have g : ∀ y, lives (plan.W μ n) y →
      0 ≤ plan.openAt μ n n y ∧ plan.openAt μ n n y ≤ 1 := by
    intro y l
    obtain ⟨x,rfl⟩ := (plan.mask (words [] n)).lift μ l
    rw [← plan.open_all μ (le_refl n),plan.alive_eq μ]
    split <;> simp
  rw [plan.at_open μ (le_refl n)]
  refine ⟨mul_nonneg (Real.exp_pos _).le (U_nn wn fun y l => (g y l).1),?_⟩
  refine le_trans (mul_le_mul_of_nonneg_left (U_mono wn (plan.bdd_open μ n n)
    (bdd_const 1) (fun y l => (g y l).2)) (Real.exp_pos _).le) ?_
  rw [U_const,one_mul,Real.exp_neg,inv_mul_cancel₀ (Real.exp_pos _).ne']

theorem expected_finite (p : Summable (plan.survival μ)) :
    plan.expectedTime μ = ENNReal.ofReal (plan.mean μ) :=
  (ENNReal.ofReal_tsum_of_nonneg (fun n => (plan.survival_bounds μ n).1) p).symm

theorem finite_iff_summable : plan.expectedTime μ ≠ ∞ ↔ Summable (plan.survival μ) := by
  constructor
  · intro p
    have q := ENNReal.summable_toReal (f := fun n => ENNReal.ofReal (plan.survival μ n)) p
    have g (n : ℕ) := ENNReal.toReal_ofReal (plan.survival_bounds μ n).1
    simpa only [g] using q
  exact fun p => by rw [plan.expected_finite μ p]; exact ENNReal.ofReal_ne_top

#print axioms expectedTime_eq
#print axioms finite_iff_summable
end
end Aloha.Reference.Policy
