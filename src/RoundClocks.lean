import ClockLoss

/-! Exact finite approximations of the exponential clocks. Fin n records
one of n bins, none a clock beyond the cutoff. The rounding is upwards,
so ties cost us only a vanishing factor. -/
namespace Aloha.Clock
open Real Normal Finset Filter Topology
open scoped Classical
noncomputable section

def step (a : ℝ) (n : ℕ) := clock a/n
def atEnd (a : ℝ) (n k : ℕ) := (k:ℝ)*step a n
def bin (a : ℝ) (n k : ℕ) :=
  exp (-a*atEnd a n k)-exp (-a*atEnd a n (k+1))
def time (a : ℝ) {n : ℕ} (h : Option (Fin n)) :=
  match h with
  | none => 0
  | some k => atEnd a n (k.val+1)
def weight (a : ℝ) {n : ℕ} (h : Option (Fin n)) :=
  match h with
  | none => exp (-a*clock a)
  | some k => bin a n k.val

variable {a u r : ℝ} {n : ℕ}

theorem step_nn (a : ℝ) (n : ℕ) : 0 ≤ step a n :=
  div_nonneg (clock_nn _) (by positivity)
theorem end_nn (a : ℝ) (n k : ℕ) : 0 ≤ atEnd a n k :=
  mul_nonneg (by positivity) (step_nn _ _)
theorem last (a : ℝ) (hn : 0 < n) : atEnd a n n = clock a := by
  exact mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)
@[simp] theorem start (a : ℝ) (n : ℕ) : atEnd a n 0 = 0 := by simp [atEnd]
theorem increment (a : ℝ) (n k : ℕ) : atEnd a n (k+1) = atEnd a n k+step a n := by
  simp [atEnd,add_mul]

theorem bin_nn (p : 0 < a) (n k : ℕ) : 0 ≤ bin a n k := by
  apply sub_nonneg.mpr (exp_le_exp.mpr _)
  rw [increment]
  exact mul_le_mul_of_nonpos_left (le_add_of_nonneg_right (step_nn _ _)) (neg_nonpos.mpr p.le)

theorem weight_nn (p : 0 < a) (h : Option (Fin n)) : 0 ≤ weight a h := by
  cases h with
  | none => exact (exp_pos _).le
  | some k => exact bin_nn p n k.val

theorem cumulative (a : ℝ) (n k : ℕ) :
    ∑ i ∈ range k, bin a n i = 1-exp (-a*atEnd a n k) := by
  unfold bin
  rw [sum_range_sub' (fun i => exp (-a*atEnd a n i))]
  simp

theorem total_on (a : ℝ) (hn : 0 < n) :
    ∑ k : Fin n, bin a n k.val = chance a (clock a) := by
  rw [Fin.sum_univ_eq_sum_range (bin a n),cumulative,last a hn,chance]
  congr 2
  ring

theorem weight_sum (a : ℝ) (hn : 0 < n) :
    ∑ h : Option (Fin n), weight a h = 1 := by
  rw [Fintype.sum_option]
  change exp (-a*clock a)+(∑ k : Fin n, bin a n k.val) = 1
  rw [total_on a hn,chance,show -a*clock a = -clock a*a by ring]
  ring

theorem below_aux (p : 0 < a) (un : 0 ≤ u) (n k : ℕ) :
    (∑ i ∈ range k, if atEnd a n (i+1) ≤ u then bin a n i else 0) ≤
      1-exp (-a*min u (atEnd a n k)) := by
  induction k with
  | zero => simp [min_eq_right un]
  | succ k ih =>
    rw [sum_range_succ]
    split
    · rename_i h
      rw [min_eq_right h]
      have q := sum_le_sum (s:=range k) (fun i _ =>
        show (if atEnd a n (i+1) ≤ u then bin a n i else 0) ≤ bin a n i from
        by split <;> first | exact le_rfl | exact bin_nn p n i)
      rw [cumulative] at q
      unfold bin at q ⊢
      linarith
    rw [add_zero]
    apply ih.trans
    have z : atEnd a n k ≤ atEnd a n (k+1) := by
      rw [increment]
      exact le_add_of_nonneg_right (step_nn _ _)
    exact sub_le_sub_left (exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (min_le_min_left _ z) (neg_nonpos.mpr p.le))) _

theorem below (p : 0 < a) (un : 0 ≤ u) (hn : 0 < n) :
    (∑ k : Fin n, if atEnd a n (k.val+1) ≤ u then bin a n k.val else 0) ≤
      1-exp (-a*min u (clock a)) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if atEnd a n (i+1) ≤ u then bin a n i else 0)]
  simpa only [last a hn] using below_aux p un n n

theorem correction (a d : ℝ) : Tendsto (fun n => exp (-d*step a n)) atTop (𝓝 1) := by
  have t : Tendsto (step a) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  simpa using (t.const_mul (-d)).rexp

#print axioms below
end
end Aloha.Clock
