import ClockLoss
import ReferenceWeights

/-! Quantitative probability that no unrevealed alternative repairs
a given broken collision. Only the sum of overlap lengths is used. -/
namespace Aloha.Clock
open Real Normal MeasureTheory Finset
noncomputable section

structure Race (ι : Type) where
  cells : Finset ι
  len : ι → ℝ
  portion : ι → ℝ
  pos : ∀ i ∈ cells, 0 < len i
  nonneg : ∀ i ∈ cells, 0 ≤ portion i
  bound : ∀ i ∈ cells, portion i ≤ len i

variable {ι : Type} {a b d u : ℝ} (R : Race ι)

def Race.quiet (i : ι) (u : ℝ) :=
  1-R.portion i/R.len i*(1-exp (-R.len i * min u (clock (R.len i))))
def Race.clear (u : ℝ) := ∏ i ∈ R.cells, R.quiet i u
def Race.width := ∑ i ∈ R.cells, R.portion i
def Race.protection (a : ℝ) := ∫ u in (0:ℝ)..clock a, exp (-a*u)*R.clear u

theorem Race.quietLower (i : ι) (hi : i ∈ R.cells) (u : ℝ) :
    exp (-R.portion i*u) ≤ R.quiet i u := by
  have p := R.pos i hi
  have q := Reference.overlap p (R.nonneg i hi) (R.bound i hi) u
  have c := mul_le_mul_of_nonneg_left (sub_le_sub_left (exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (min_le_left u (clock (R.len i))) (neg_nonpos.mpr p.le))) 1)
    (div_nonneg (R.nonneg i hi) p.le)
  unfold quiet
  linarith

theorem Race.exclusion (u : ℝ) : exp (-R.width*u) ≤ R.clear u := by
  unfold width clear
  rw [← sum_neg_distrib,sum_mul,exp_sum]
  exact prod_le_prod (fun _ _ => (exp_pos _).le) fun i hi => R.quietLower i hi u

theorem Race.density {q : ℝ} (ap : 0 < a) :
    q/a * (∫ u in (0:ℝ)..clock a, (a*exp (-a*u))*R.clear u) = q*R.protection a := by
  simp_rw [mul_assoc a,intervalIntegral.integral_const_mul]
  unfold protection
  field_simp

theorem Race.shortfall (h : R.width ≤ d-b) : duration (d+(a-b)) (clock a) ≤ R.protection a := by
  apply intervalIntegral.integral_mono_on (clock_nn _)
  · apply Continuous.intervalIntegrable; fun_prop
  · apply Continuous.intervalIntegrable
    unfold clear quiet
    fun_prop
  intro u hu
  apply le_trans _ (mul_le_mul_of_nonneg_left (R.exclusion u) (exp_pos _).le)
  rw [← exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right h hu.1]

theorem Race.earns {q : ℝ} (h : R.width ≤ d-b) (qn : 0 ≤ q) :
    q*log 2*duration (L+(a-b)) (clock a) ≤
      q*log 2*R.protection a+q*loss a (a-b) d := by
  have p := mul_le_mul_of_nonneg_left (R.shortfall (a:=a) h) (mul_nonneg qn bitsPos.le)
  unfold loss
  linarith

#print axioms Race.exclusion
#print axioms Race.earns
end
end Aloha.Clock
