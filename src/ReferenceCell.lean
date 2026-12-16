import Increasing

/-! The reference success kernel is separated from w₁/Z. Applying the
three normalizer branches to an arbitrary increasing condition on a
Poisson cell, including the zero-length case. -/
namespace Aloha.Reference
open Real Poisson Normal Price
noncomputable section

def singletonWeight (a : ℝ) := 1-chance a (clock a)
def crowdedWeight (a : ℝ) := chance a (clock a) * (lam*a) / many (lam*a)
def kernel (a : ℝ) := byCount 0 (singletonWeight a) (crowdedWeight a)
def total (a u v : ℝ) (k : ℕ) :=
  exp (u-log (Z a u v (clock a))) * (if k = 0 then 1 else 0) +
  exp (v-log (Z a u v (clock a))) * kernel a k +
  exp (-log (Z a u v (clock a))) * (if 2 ≤ k then 1 else 0)

theorem one_nn (a : ℝ) : 0 ≤ singletonWeight a := by
  simp [singletonWeight,chance,le_of_lt (exp_pos _)]
theorem two_nn {a : ℝ} (an : 0 ≤ a) : 0 ≤ crowdedWeight a := by
  rcases an.eq_or_lt with q|p
  · simp [← q,crowdedWeight]
  exact div_nonneg (mul_nonneg (chance_nn p.le (clock_nn _))
    (mul_pos lam_pos p).le) (denom (mul_pos lam_pos p)).2.le

theorem kernel_nn {a : ℝ} (an : 0 ≤ a) (k : ℕ) : 0 ≤ kernel a k := by
  unfold kernel byCount
  split_ifs
  · exact le_rfl
  · exact one_nn _
  · exact two_nn an

theorem bdd_total {A : Type} (a u v : ℝ) (k : A → ℕ) :
    Bdd (fun x => total a u v (k x)) :=
  ((bdd_const _).mul ((bdd_const _).ite (bdd_const _) (fun x => k x = 0)) |>.add
    ((bdd_const _).mul (bdd_byCount _ _ _ k))).add
      ((bdd_const _).mul ((bdd_const _).ite (bdd_const _) (fun x => 2 ≤ k x)))

theorem total_repr {a u v : ℝ} (zp : 0 < Z a u v (clock a)) (k : ℕ) :
    total a u v k = (1/Z a u v (clock a)) *
      byCount (exp u) (weight1 v (chance a (clock a)))
        (1+weight2 (lam*a) v (chance a (clock a))) k := by
  unfold total kernel byCount weight1 weight2 singletonWeight crowdedWeight
  rw [exp_sub,exp_sub,exp_neg,exp_log zp]
  match k with
  | 0 => norm_num; ring
  | 1 => norm_num; ring
  | k+2 =>
    simp only [if_neg (by omega : ¬ k+2 = 0), if_neg (by omega : ¬ k+2 = 1),
      if_pos (by omega : 2 ≤ k+2)]
    ring

variable {K : Type} [Fintype K] {w : K → ℝ} {a u v : ℝ} {E : Multiset K → Prop}

theorem cell_pos (wn : 0 ≤ w) (area : size w = lam*a) (up : Up E)
    (ap : 0 < a) (u v : ℝ) :
    U w (fun x => total a u v x.card * ind E x) ≤ U w (ind E) := by
  have t := admissible_masses wn up
  rw [area] at t
  have b := Bdd.indicator E
  have e := submass ap t u v
  simp_rw [total_repr (Z_pos ap (clock_nn _)),mul_assoc (1/Z a u v (clock a))]
  rw [U_mul,weighted wn b,pieces wn b]
  apply le_trans _ e
  unfold value
  exact le_of_eq (by ring)

theorem zero_area (wn : 0 ≤ w) (area : size w = 0) : w = 0 := by
  funext k
  apply le_antisymm _ (wn k)
  exact (Finset.single_le_sum (f:=w) (fun l _ => wn l) (Finset.mem_univ k)).trans_eq area

theorem cell (wn : 0 ≤ w) (area : size w = lam*a) (up : Up E) (an : 0 ≤ a)
    (null : a = 0 → u = 0 ∧ v = 0) :
    U w (fun x => total a u v x.card * ind E x) ≤ U w (ind E) := by
  rcases an.eq_or_lt with h|p
  · obtain ⟨rfl,rfl⟩ := null h.symm
    rw [← h,mul_zero] at area
    rw [zero_area wn area,Poisson.zero,Poisson.zero,← h]
    simp [total,kernel,byCount,Z,Normal.first,Normal.second,Normal.third]
  exact cell_pos wn area up p u v

#print axioms cell
end
end Aloha.Reference
