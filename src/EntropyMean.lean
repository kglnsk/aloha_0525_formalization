import SwapLabels

/-! Average over all label orders. A zero-mass word is included.
The two-choice experiment uses the existence of a feasible labeling.
This is slightly stronger than testing the union of both lists. -/
namespace Aloha.Info.Cells
open Finset Clock Discrete Bits Real
open scoped Classical
noncomputable section

variable {J I K : Type} [Fintype J] [Fintype K] (C : Cells J I K)
variable {n : ℕ}

def amount (d : ℝ) (z : Sample J K n) (e : Labels J) :=
  if e ∈ C.labelSet z then 1+d+log 2*(C.locks z e).card else 0
def avg (n : ℕ) (d : ℝ) (e : Labels J) :=
  ∑ z : Sample J K n, C.prob z*C.amount d z e
def possibleMass (n : ℕ) :=
  pr (fun z : Sample J K n => C.prob z) (fun z => (C.labelSet z).Nonempty)

theorem exchangeable (n : ℕ) (d : ℝ) (e : Labels J) :
    C.avg n d e = C.avg n d (fun _ => false) := by
  unfold avg
  rw [← Equiv.sum_comp (exchange e) (fun z : Sample J K n => C.prob z*C.amount d z (fun _ => false))]
  refine sum_congr rfl fun z _ => ?_
  change _ = C.prob (swap e z)*C.amount d (swap e z) (fun _ => false)
  rw [swap_prob]
  simp only [amount,swap_zero,swap_locks]

theorem local_sum (d : ℝ) (z : Sample J K n) :
    (∑ e, C.amount d z e) ≤
      if (C.labelSet z).Nonempty then exp d * 2^Fintype.card J else 0 := by
  have eq : univ.filter (fun e => e ∈ C.labelSet z) = C.labelSet z := by ext; simp
  unfold amount
  rw [← sum_filter,eq]
  exact entropy (C.labelSet z) (C.order z.2) d

theorem entropy_bound (n : ℕ) (d : ℝ) :
    C.avg n d (fun _ => false) ≤ exp d*C.possibleMass n := by
  have sum : ∑ e, C.avg n d e = 2^Fintype.card J * C.avg n d (fun _ => false) := by
    rw [sum_congr rfl (fun e _ => C.exchangeable n d e)]
    simp [Labels]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^Fintype.card J)
  rw [← sum,possibleMass,pr_ite,mul_sum,mul_sum]
  unfold avg
  rw [sum_comm]
  refine sum_le_sum fun z _ => ?_
  rw [← mul_sum]
  apply le_trans (mul_le_mul_of_nonneg_left (C.local_sum d z) (C.prob_nn z))
  split <;> apply le_of_eq <;> ring

#print axioms entropy_bound
end
end Aloha.Info.Cells
