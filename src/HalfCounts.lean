import ScriptBins

/-! Conditional means at a binary split. If at least two packets
reach a node, each child is empty with probability at most 1/4. -/
namespace Aloha.Access
open Finset Poisson
open scoped Classical
noncomputable section

variable {K L X : Type}

def fair (_ : Bool) : ℝ := 1/2

theorem fair_nn : 0 ≤ fair := fun _ => by norm_num [fair]
theorem fair_one : size fair = 1 := by norm_num [size,fair,Fintype.sum_bool]

def number (i : Bool) (x : Multiset Bool) : ℝ := (takeSet {i} x).card
def emptyBin (i : Bool) (x : Multiset Bool) : ℝ := if (takeSet {i} x).card = 0 then 1 else 0

theorem fair_mean (i : Bool) (n : ℕ) : draw fair n (number i) = n/2 := by
  induction n with
  | zero => simp [draw,number,takeSet]
  | succ n ih =>
    have e (b : Bool) : (fun x => number i (b ::ₘ x)) =
        fun x => number i x + if b = i then 1 else 0 := by
      funext x
      by_cases h : b = i <;> simp [number,take_cons,h]
    rw [draw]
    simp_rw [e,draw_add,ih,draw_const fair_one]
    cases i <;> norm_num [Fintype.sum_bool,fair] <;> ring

theorem fair_empty (i : Bool) (n : ℕ) : draw fair n (emptyBin i) = (1/2)^n := by
  induction n with
  | zero => simp [draw,emptyBin,takeSet]
  | succ n ih =>
    have e (b : Bool) : (fun x => emptyBin i (b ::ₘ x)) =
        fun x => (if b = i then 0 else 1) * emptyBin i x := by
      funext x
      by_cases h : b = i <;> simp [emptyBin,take_cons,h]
    rw [draw]
    simp_rw [e,draw_mul,ih]
    cases i <;> norm_num [Fintype.sum_bool,fair,pow_succ] <;> ring

/-- 1 + 4 (k-1)⁺ written as an affine function plus the cost of
an empty root. -/
def budget (k : ℕ) : ℝ := 4 * k + (-3) + if k = 0 then 4 else 0

theorem budget_nn (k : ℕ) : 0 ≤ budget k := by
  by_cases h : k = 0
  · norm_num [budget,h]
  have e : (1:ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
  simp only [budget,h,if_false]
  linarith

theorem budget_le (k : ℕ) : budget k ≤ 1 + 4*k := by
  unfold budget; split <;> linarith

theorem split_budget (i : Bool) (n : ℕ) (u : 2 ≤ n) :
    draw fair n (fun x => budget (takeSet {i} x).card) ≤ 2*n - 2 := by
  have e (x : Multiset Bool) : budget (takeSet {i} x).card =
      4 * number i x + (-3) + 4 * emptyBin i x := by
    unfold budget number emptyBin
    split <;> ring
  simp only [e,draw_add,draw_mul,draw_const fair_one,fair_mean,fair_empty]
  have h := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) u
  linarith

#print axioms split_budget
end
end Aloha.Access
