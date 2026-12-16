import Rates
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Extension volumes. All infinite sums below are formalized
using HasSum. The case of a zero-length region is included. -/
namespace Aloha.Volume
open Finset
noncomputable section

def term (d : ℕ) (r : ℝ) (n : ℕ) := (d.factorial : ℝ) * r^n / (n+d).factorial
def K (d : ℕ) (r : ℝ) := ∑' n : ℕ, term d r n

theorem expSeries (r : ℝ) : HasSum (fun n : ℕ => r^n / n.factorial) (Real.exp r) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp r

theorem term_zero (d : ℕ) (r : ℝ) : term d r 0 = 1 := by
  simp [term, Nat.factorial_ne_zero]

theorem term_nonneg {r : ℝ} (h : 0 ≤ r) (d n : ℕ) : 0 ≤ term d r n := by
  unfold term
  positivity

theorem term_succ (n d : ℕ) (r : ℝ) :
    term d r (n+1) = term d r n * r / ((n:ℝ)+d+1) := by
  unfold term
  rw [show n+1+d = n+d+1 by omega,Nat.factorial_succ,pow_succ]
  push_cast
  have fac : 0 < ((n+d).factorial : ℝ) := by positivity
  field_simp

theorem term_summable {r : ℝ} (hr : 0 ≤ r) (d : ℕ) : Summable (term d r) := by
  apply Summable.of_nonneg_of_le (term_nonneg hr d) _ ((expSeries r).summable.mul_left (d.factorial : ℝ))
  intro n
  unfold term
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  exact Nat.cast_le.mpr (Nat.factorial_le (Nat.le_add_right n d))

theorem kSum {r : ℝ} (hr : 0 ≤ r) (d : ℕ) : HasSum (term d r) (K d r) :=
  (term_summable hr d).hasSum

theorem kNonneg {r : ℝ} (hr : 0 ≤ r) (d : ℕ) : 0 ≤ K d r :=
  tsum_nonneg (term_nonneg hr d)

theorem oneK1 {r : ℝ} (hr : 0 ≤ r) : 1 + r*K 1 r = Real.exp r := by
  have add := (hasSum_nat_add_iff' 1).mpr (expSeries r)
  have tail : HasSum (fun n : ℕ => r^(n+1)/(n+1).factorial) (r*K 1 r) := by
    refine (kSum hr 1).mul_left r |>.congr_fun ?_
    intro n
    simp [term,pow_succ]
    ring
  have eq := tail.unique add
  norm_num at eq
  linarith

theorem scaling (n : ℕ) : ((n:ℝ)+1)*(n+2) ≤ 2*3^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ]
    push_cast
    nlinarith [sq_nonneg (n : ℝ)]

/-- Coefficientwise proof of the Jensen estimate for K₂. -/
theorem k2Exp {r : ℝ} (hr : 0 ≤ r) : Real.exp (r/3) ≤ K 2 r := by
  apply hasSum_le _ (expSeries (r/3)) (kSum hr 2)
  intro n
  rw [div_pow]
  unfold term
  rw [show n+2 = (n+1)+1 by omega,Nat.factorial_succ,Nat.factorial_succ]
  norm_num [Nat.factorial]
  have hp := Nat.factorial_pos n
  have hf : 0 < (n.factorial:ℝ) := by exact_mod_cast hp
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left (scaling n) (show 0 ≤ r^n by positivity)]

theorem k1Poly {s : ℝ} (hs : 0 ≤ s) :
    1+s/2+s^2/6+s^3/24 ≤ K 1 s := by
  have h := (term_summable hs 1).sum_le_tsum (range 4) (fun n _ => term_nonneg hs 1 n)
  change _ ≤ K 1 s at h
  norm_num [sum_range_succ,term,Nat.factorial] at h
  linarith

theorem k2Poly {r : ℝ} (hr : 0 ≤ r) :
    1+r/3+r^2/12+r^3/60 ≤ K 2 r := by
  have h := (term_summable hr 2).sum_le_tsum (range 4) (fun n _ => term_nonneg hr 2 n)
  change _ ≤ K 2 r at h
  norm_num [sum_range_succ,term,Nat.factorial] at h
  linarith

def polynomial (a : ℝ) := 1+a/3+a^2/12+a^3/72

theorem productPoly {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    polynomial (r+s) ≤ K 2 r * K 1 s := by
  apply le_trans _ (mul_le_mul (k2Poly hr) (k1Poly hs) (by positivity) (kNonneg hr 2))
  unfold polynomial
  apply sub_nonneg.mp
  ring_nf
  positivity

def Extends (d : ℕ) (r : ℝ) (V : ℕ → ℝ) :=
  ∀ n : ℕ, r*V n ≤ ((n:ℝ)+d+1)*V (n+1)

theorem extendLower {d : ℕ} {r : ℝ} {V : ℕ → ℝ} (hr : 0 ≤ r) (ext : Extends d r V)
    (n : ℕ) : term d r n * V 0 ≤ V n := by
  induction n with
  | zero => rw [term_zero,one_mul]
  | succ n ih =>
    rw [term_succ,div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity : 0 < (n:ℝ)+d+1)).mpr
    have := mul_le_mul_of_nonneg_left ih hr
    linarith [ext n]

theorem extendSum {d : ℕ} {r : ℝ} {V : ℕ → ℝ} {L : ℝ}
    (hr : 0 ≤ r) (ext : Extends d r V) (total : HasSum V L) :
    K d r * V 0 ≤ L :=
  hasSum_le (extendLower hr ext) ((kSum hr d).mul_right (V 0)) total

/-- Keep the full V₃₀ correction, whose cost is below h. -/
theorem extendCorrection {r : ℝ} {V : ℕ → ℝ} {L : ℝ}
    (hr : 0 ≤ r) (ext : Extends 2 r V) (total : HasSum V L) :
    K 2 r * V 0 + (V 1 - r/3*V 0) ≤ L := by
  have low := (hasSum_nat_add_iff' 2).mpr ((kSum hr 2).mul_right (V 0))
  have high := (hasSum_nat_add_iff' 2).mpr total
  have est := hasSum_le (fun n => extendLower hr ext (n+2)) low high
  norm_num [sum_range_succ,term,Nat.factorial] at est
  linarith

/-- Two independent regions; v 0 0 represents V₂₁. -/
theorem extendProduct {r s : ℝ} {V : ℕ → ℕ → ℝ} {L : ℕ → ℝ} {total : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s)
    (rows : ∀ i, Extends 1 s (V i)) (col : Extends 2 r (fun i => V i 0))
    (rs : ∀ i, HasSum (V i) (L i)) (sum : HasSum L total) :
    K 2 r * K 1 s * V 0 0 ≤ total := by
  rw [mul_assoc]
  apply hasSum_le _ ((kSum hr 2).mul_right (K 1 s * V 0 0)) sum
  intro i
  have le := mul_le_mul_of_nonneg_left (extendLower hr col i) (kNonneg hs 1)
  exact (show term 2 r i * (K 1 s * V 0 0) ≤ K 1 s * V i 0 by
    change K 1 s * (term 2 r i * V 0 0) ≤ K 1 s * V i 0 at le
    linarith).trans (extendSum hs (rows i) (rs i))

#print axioms k2Exp
#print axioms productPoly
#print axioms extendCorrection
#print axioms extendProduct
end
end Aloha.Volume
