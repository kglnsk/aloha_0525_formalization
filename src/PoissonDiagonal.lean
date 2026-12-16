import PoissonSeries

/-! Superposition at each cardinality. The recurrence counts the two
possible sources of a distinguished point. -/
namespace Aloha.Poisson
open Finset
noncomputable section

def diag (h : ℕ → ℕ → ℝ) (n : ℕ) := ∑ k ∈ range (n+1), h k (n-k)

theorem diag_step (h : ℕ → ℕ → ℝ) (n : ℕ) :
    (n+1:ℝ)*diag h (n+1) =
      diag (fun i j => ((i:ℝ)+1)*h (i+1) j + ((j:ℝ)+1)*h i (j+1)) n := by
  unfold diag
  have split : (n+1:ℝ)*(∑ k ∈ range (n+1+1), h k (n+1-k)) =
      (∑ k ∈ range (n+1+1), (k:ℝ)*h k (n+1-k)) +
      (∑ k ∈ range (n+1+1), ((n+1-k:ℕ):ℝ)*h k (n+1-k)) := by
    rw [mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun k hk => ?_
    have l : k ≤ n+1 := Nat.le_of_lt_succ (mem_range.mp hk)
    rw [Nat.cast_sub l, Nat.cast_add, Nat.cast_one]
    ring
  rw [split,sum_range_succ' (fun k => (k:ℝ)*h k (n+1-k)),
    sum_range_succ (fun k => ((n+1-k:ℕ):ℝ)*h k (n+1-k))]
  simp only [Nat.cast_zero,zero_mul,add_zero,Nat.sub_self,Nat.add_sub_add_right,
    Nat.cast_add,Nat.cast_one]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun k hk => ?_
  have l : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
  rw [show n+1-k = n-k+1 by omega,Nat.cast_add,Nat.cast_one]

variable {K : Type} [Fintype K] (w v : K → ℝ) (f : Multiset K → ℝ)

def mixed (i j : ℕ) := vol w i (fun x => vol v j (fun y => f (x+y)))

theorem first (i j : ℕ) :
    ((i:ℝ)+1)*mixed w v f (i+1) j =
      ∑ k, w k*mixed w v (fun z => f (k ::ₘ z)) i j := by
  unfold mixed
  rw [vol,mul_div_cancel₀ _ (by positivity)]
  simp only [Multiset.cons_add]

theorem second (i j : ℕ) :
    ((j:ℝ)+1)*mixed w v f i (j+1) =
      ∑ k, v k*mixed w v (fun z => f (k ::ₘ z)) i j := by
  unfold mixed
  rw [← vol_mul]
  have h (x : Multiset K) : ((j:ℝ)+1)*vol v (j+1) (fun y => f (x+y)) =
      ∑ k, v k * vol v j (fun y => f (k ::ₘ (x+y))) := by
    rw [vol,mul_div_cancel₀ _ (by positivity)]
    simp only [Multiset.add_cons]
  simp_rw [h]
  rw [vol_sum w i univ (fun k x => v k * vol v j (fun y => f (k ::ₘ (x+y))))]
  exact sum_congr rfl fun k _ => vol_mul w i (v k) _

theorem vol_add (n : ℕ) : vol (w+v) n f = diag (mixed w v f) n := by
  induction n generalizing f with
  | zero => simp [diag,mixed,vol]
  | succ n ih =>
    rw [vol,div_eq_iff (by positivity),mul_comm _ ((n:ℝ)+1),diag_step]
    have h (k : K) := ih (fun z => f (k ::ₘ z))
    simp_rw [h,diag,first,second,← sum_add_distrib,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [Pi.add_apply,add_mul]

#print axioms vol_add
end
end Aloha.Poisson
