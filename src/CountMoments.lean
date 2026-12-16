import AccessScript
import VolTools
import PoissonMean

/-! Expectations of bounded statistics on finite packet alphabets.
The two domination lemmas allow an unbounded affine or quadratic
error in the initial population. -/
namespace Aloha.Access
open Finset Poisson
open scoped Classical
noncomputable section

variable {K L X : Type}

open Real

variable [Fintype K]

def avg (w : K → ℝ) (f : Multiset K → ℝ) := exp (-size w) * U w f

variable {w : K → ℝ} {f g : Multiset K → ℝ}

@[simp] theorem avg_const (w : K → ℝ) (b : ℝ) : avg w (fun _ => b) = b := by
  rw [avg,U_const,exp_neg,mul_left_comm,inv_mul_cancel₀ (exp_pos _).ne',mul_one]

theorem avg_mono (wn : 0 ≤ w) (hf : Bdd f) (hg : Bdd g)
    (h : ∀ x, f x ≤ g x) : avg w f ≤ avg w g :=
  mul_le_mul_of_nonneg_left (U_mono wn hf hg (fun x _ => h x)) (exp_pos _).le

theorem avg_nn (wn : 0 ≤ w) (h : ∀ x, 0 ≤ f x) : 0 ≤ avg w f :=
  mul_nonneg (exp_pos _).le (U_nn wn fun x _ => h x)

theorem avg_add (wn : 0 ≤ w) (hf : Bdd f) (hg : Bdd g) :
    avg w (fun x => f x + g x) = avg w f + avg w g := by
  rw [avg,avg,avg,U_plus wn hf hg,mul_add]

theorem avg_sub (wn : 0 ≤ w) (hf : Bdd f) (hg : Bdd g) :
    avg w (fun x => f x - g x) = avg w f - avg w g := by
  rw [avg,avg,avg,U_minus wn hf hg,mul_sub]

theorem avg_mul (w : K → ℝ) (c : ℝ) (f : Multiset K → ℝ) :
    avg w (fun x => c * f x) = c * avg w f := by
  rw [avg,avg,U_mul,mul_left_comm]

theorem avg_mul_right (w : K → ℝ) (c : ℝ) (f : Multiset K → ℝ) :
    avg w (fun x => f x * c) = avg w f * c := by
  rw [avg,avg,U_mul_right,mul_assoc]

theorem avg_sum (wn : 0 ≤ w) {I : Type} (s : Finset I) (f : I → Multiset K → ℝ)
    (b : ∀ i ∈ s, Bdd (f i)) :
    avg w (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, avg w (f i) := by
  simp only [avg,U_sum wn s f b,mul_sum]

theorem avg_split {v : K → ℝ} (wn : 0 ≤ w) (vn : 0 ≤ v) (hf : Bdd f) :
    avg (w+v) f = avg w (fun x => avg v (fun y => f (x+y))) := by
  simp only [avg,Poisson.split wn vn hf,size_add,neg_add,exp_add,U_mul,mul_assoc]

theorem avg_error (wn : 0 ≤ w) (hf : Bdd f) (hg : Bdd g)
    {a : ℕ → ℝ} {b : ℝ} (p : HasSum (fun n => a n * coeff (size w) n) (b * exp (size w)))
    (h : ∀ x, f x ≤ g x + a x.card) : avg w f ≤ avg w g + b := by
  have t := ((Poisson.summable wn hg).hasSum.add p)
  have z : U w f ≤ U w g + b * exp (size w) := by
    refine le_of_tendsto_of_tendsto (Poisson.summable wn hf).hasSum t ?_
    apply Filter.Eventually.of_forall
    intro s
    apply sum_le_sum
    intro n _
    rw [← vol_const,← vol_plus]
    exact vol_mono wn (fun x _ e => by rw [← e]; exact h x)
  have e := mul_le_mul_of_nonneg_left z (exp_pos (-size w)).le
  rw [mul_add,mul_left_comm _ b,exp_neg,inv_mul_cancel₀ (exp_pos _).ne',
    mul_one,← exp_neg] at e
  exact e

theorem second_series (A : ℝ) :
    HasSum (fun n : ℕ => (n:ℝ)^2 * coeff A n) ((A^2 + A) * exp A) := by
  apply (hasSum_nat_add_iff' 1).mp
  simp only [sum_range_one,Nat.cast_zero,zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul,sub_zero]
  have e (n : ℕ) : (↑(n+1):ℝ)^2 * coeff A (n+1) =
      A * ((n:ℝ) * coeff A n + coeff A n) := by
    rw [step_coeff,Nat.cast_succ]
    field_simp
  simp_rw [e]
  rw [show (A^2 + A) * exp A = A * (A * exp A + exp A) by ring]
  exact ((mean_series A).add (Volume.expSeries A)).mul_left A

theorem variance_series (A : ℝ) :
    HasSum (fun n : ℕ => ((n:ℝ)-A)^2 * coeff A n) (A * exp A) := by
  have t := ((second_series A).sub ((mean_series A).mul_left (2*A))).add
    ((Volume.expSeries A).mul_left (A^2))
  change HasSum (fun n : ℕ => (n:ℝ)^2 * coeff A n - 2*A*(n * coeff A n) +
    A^2 * coeff A n) _ at t
  rw [show (fun n : ℕ => ((n:ℝ)-A)^2 * coeff A n) = fun n : ℕ =>
    (n:ℝ)^2 * coeff A n - 2*A*(n * coeff A n) + A^2 * coeff A n by funext; ring,
    show A * exp A = (A^2 + A) * exp A - 2*A*(A*exp A) + A^2*exp A by ring]
  exact t

theorem avg_count (wn : 0 ≤ w) (hf : Bdd f) (hg : Bdd g) (c : ℝ)
    (h : ∀ x, f x ≤ g x + c * x.card) : avg w f ≤ avg w g + c * size w := by
  apply avg_error wn hf hg (a := fun n => c * n) _ h
  simp only [mul_assoc]
  exact (mean_series _).mul_left c

theorem avg_variance (wn : 0 ≤ w) (hf : Bdd f) (hg : Bdd g) (c : ℝ)
    (h : ∀ x, f x ≤ g x + c * ((x.card:ℝ) - size w)^2) :
    avg w f ≤ avg w g + c * size w := by
  apply avg_error wn hf hg (a := fun n => c * ((n:ℝ) - size w)^2) _ h
  simp only [mul_assoc]
  exact (variance_series _).mul_left c

theorem Script.mean_le (s : Script K) (wn : 0 ≤ w) : avg w s.delivered ≤ size w := by
  simpa using avg_count wn s.wins_bdd (bdd_const 0) 1
    (fun x => by simpa using s.count_le x)

#print axioms avg_variance
end
end Aloha.Access
