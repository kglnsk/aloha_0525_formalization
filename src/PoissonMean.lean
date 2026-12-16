import TrueTree

/-! No assumption about conditional counts at a random stopping time
is needed. Cut off the count in the independent initial process at L.
The deficit of completed words costs at most L times their missing mass. -/
namespace Aloha.Poisson
open Finset Real Filter Topology
noncomputable section

def deficit (L n : ℕ) : ℝ := max ((L:ℝ)-n) 0
def gap {K : Type} (L : ℕ) (x : Multiset K) := deficit L x.card
def partialMean (A : ℝ) (L : ℕ) := exp (-A)*(∑ n ∈ range L, (n:ℝ)*coeff A n)

theorem mean_series (A : ℝ) : HasSum (fun n : ℕ => (n:ℝ)*coeff A n) (A*exp A) := by
  apply (hasSum_nat_add_iff' 1).mp
  simp only [sum_range_one,Nat.cast_zero,zero_mul,sub_zero]
  have e (n : ℕ) : (↑(n+1):ℝ)*coeff A (n+1) = A*(A^n/n.factorial) := by
    rw [step_coeff,Nat.cast_add,Nat.cast_one,mul_div_cancel₀ _ (by positivity)]
    rfl
  simp_rw [e]
  exact (Volume.expSeries _).mul_left _

theorem partial_tendsto (A : ℝ) : Tendsto (partialMean A) atTop (𝓝 A) := by
  have t := (mean_series A).tendsto_sum_nat.const_mul (exp (-A))
  rw [exp_neg,mul_left_comm,inv_mul_cancel₀ (exp_pos A).ne',mul_one] at t
  rw [← exp_neg] at t
  exact t

variable {K : Type}

theorem gap_nn (L : ℕ) (x : Multiset K) : 0 ≤ gap L x := le_max_right _ _
theorem gap_bdd (L : ℕ) : Bdd (gap (K:=K) L) := by
  refine ⟨L,by positivity,fun x => ?_⟩
  rw [abs_of_nonneg (gap_nn _ _)]
  exact max_le (sub_le_self _ (by positivity)) (by positivity)

variable [Fintype K] {w : K → ℝ}
theorem fixed_count (wn : 0 ≤ w) (f : ℕ → ℝ) (n : ℕ) :
    vol w n (fun x => f x.card) = f n*coeff (size w) n := by
  rw [← vol_const]
  exact vol_congr wn fun _ _ e => congrArg f e

theorem gap_bound (wn : 0 ≤ w) (L : ℕ) :
    exp (-size w)*U w (gap L) ≤ L - partialMean (size w) L := by
  let A := size w
  have s (n : ℕ) : vol w n (gap L) = deficit L n * coeff A n :=
    fixed_count wn (deficit L) n
  have u : U w (gap L) = ∑ n ∈ range L, ((L:ℝ)-n)*coeff A n := by
    unfold U
    rw [tsum_eq_sum (s:=range L)]
    · refine sum_congr rfl fun n hn => ?_
      rw [s,deficit,max_eq_left (sub_nonneg.mpr (Nat.cast_le.mpr (mem_range.mp hn).le))]
    intro n hn
    rw [s,deficit,max_eq_right (sub_nonpos.mpr (Nat.cast_le.mpr
      (le_of_not_gt (mt mem_range.mpr hn)))),zero_mul]
  have an := size_nn wn
  have m : ∑ n ∈ range L, coeff A n ≤ exp A :=
    (Volume.expSeries A).summable.sum_le_tsum _ (fun n _ => by
      unfold A; positivity) |>.trans_eq (Volume.expSeries _).tsum_eq
  have p := mul_le_mul_of_nonneg_left m (by positivity : 0 ≤ (L:ℝ))
  have z := mul_le_mul_of_nonneg_left p (exp_pos (-A)).le
  have q : exp (-A)*(L*exp A) = (L:ℝ) := by
    rw [exp_neg,mul_left_comm,inv_mul_cancel₀ (exp_pos A).ne',mul_one]
  rw [q] at z
  rw [u,partialMean]
  simp_rw [sub_mul,sum_sub_distrib,← mul_sum]
  change exp (-A)*((L:ℝ)*(∑ n ∈ range L, coeff A n) - _) ≤ ↑L-exp (-A)*_
  linarith only [z]

#print axioms gap_bound
end
end Aloha.Poisson
