import ReferenceCell

/-! Conditional on at least two points, an increasing statistic
dominates its value on two independent locations. This is proved for
the entire upper tail, including multiplicities on an atom. -/
namespace Aloha.Poisson
open Reference Finset Normal Price
noncomputable section

variable {K : Type} [Fintype K] {w p : K → ℝ} {a : ℝ} {f : Multiset K → ℝ}

def Rising {K : Type} (f : Multiset K → ℝ) : Prop := ∀ x y, f x ≤ f (x+y)
def onePoint (p : K → ℝ) (f : Multiset K → ℝ) := ∑ k, p k*f {k}
def twoPoints (p : K → ℝ) (f : Multiset K → ℝ) :=
  ∑ k, p k * ∑ l, p l*f (k ::ₘ {l})

theorem step_coeff (a : ℝ) (n : ℕ) : coeff a (n+1) = a*coeff a n/(n+1) := by
  unfold coeff
  rw [Nat.factorial_succ,pow_succ]
  push_cast
  rw [div_eq_mul_inv _ ((_+1)*_),mul_inv_rev]
  ring

theorem single_mass (w p : K → ℝ) (h : ∀ k, w k = size w * p k) (f : Multiset K → ℝ) :
    vol w 1 f = size w * onePoint p f := by
  rw [one,onePoint,mul_sum]
  exact sum_congr rfl fun k _ => by rw [h k,mul_assoc]

theorem two_vol (wn : 0 ≤ w) (h : ∀ k, w k = size w * p k) (r : Rising f) (n : ℕ) :
    twoPoints p f * coeff (size w) (n+2) ≤ vol w (n+2) f := by
  rw [step_coeff,vol,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [step_coeff,twoPoints]
  rw [sum_mul]
  refine sum_le_sum fun k _ => ?_
  have eq (b c : ℝ) : p k*b*(size w*c) = w k*(b*c) := by rw [h k]; ring
  rw [eq,vol]
  apply mul_le_mul_of_nonneg_left _ (wn k)
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [sum_mul]
  refine sum_le_sum fun l _ => ?_
  have v := vol_mono (n:=n) (f:=fun _ => f (k ::ₘ {l}))
    (g:=fun x => f (k ::ₘ l ::ₘ x)) wn (fun x _ _ => by
      simpa using r (k ::ₘ {l}) x)
  rw [vol_const] at v
  apply le_trans _ (mul_le_mul_of_nonneg_left v (wn l))
  rw [h l]
  exact le_of_eq (by ring)

theorem rest_lower (wn : 0 ≤ w) (h : ∀ k, w k = size w*p k) (r : Rising f) (b : Bdd f) :
    twoPoints p f * many (size w) ≤ rest w f := by
  rw [many,← rest_const wn]
  unfold rest
  rw [← tsum_mul_left]
  have s (g : Multiset K → ℝ) (u : Bdd g) := (summable_nat_add_iff 2).mpr (summable wn u)
  exact ((s _ (bdd_const 1)).mul_left _).tsum_le_tsum (fun n => by
    rw [vol_const,one_mul]
    exact two_vol wn h r n) (s _ b)

theorem success_lower (wn : 0 ≤ w) (ap : 0 < a) (area : size w = lam*a)
    (h : ∀ k, w k = size w*p k) (r : Rising f) (b : Bdd f) :
    (lam*a)*(singletonWeight a*onePoint p f+chance a (clock a)*twoPoints p f) ≤
      U w (fun x => kernel a x.card*f x) := by
  rw [kernel,weighted wn b,single_mass w p h,area,zero_mul,zero_add]
  have l := rest_lower wn h r b
  rw [area] at l
  have t := mul_le_mul_of_nonneg_left l (two_nn ap.le)
  have e : crowdedWeight a*many (lam*a) = chance a (clock a)*(lam*a) :=
    div_mul_cancel₀ _ (denom (mul_pos lam_pos ap)).2.ne'
  linarith only [t,congrArg (fun x => x * twoPoints p f) e]

#print axioms success_lower
end
end Aloha.Poisson
