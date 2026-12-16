import BirthMass
import ScalarSums

/-! No old constraints. Summation over the full Poisson law with
arbitrary masses and no deterministic bound on the population. -/
namespace Aloha
open Geometry Finset Poisson Shape Price Pricing Scalar
open scoped Classical
noncomputable section

namespace Poisson
variable {K : Type} [Fintype K] {w : K → ℝ} {f : Multiset K → ℝ}

theorem null_U (wn : 0 ≤ w) (z : size w = 0) (g : Multiset K → ℝ) :
    U w g = g 0 := by
  have t : ∀ k, w k = 0 := fun k => (sum_eq_zero_iff_of_nonneg (s:=univ) (f:=w)
    (fun i _ => wn i)).mp z k (mem_univ k)
  trans U w (fun _ => g 0)
  · apply U_congr wn
    intro x h
    have e : x = 0 := by
      by_contra v
      obtain ⟨k,l⟩ := Multiset.exists_mem_of_ne_zero v
      exact h k l (t k)
    rw [e]
  rw [U_const,z,Real.exp_zero,mul_one]

theorem single_le (wn : 0 ≤ w) {c : ℝ} (h : ∀ k, w k ≠ 0 → f {k} ≤ c) :
    vol w 1 f ≤ size w*c := by
  rw [one,size,sum_mul]
  refine sum_le_sum fun k _ => ?_
  by_cases q : w k = 0
  · simp [q]
  exact mul_le_mul_of_nonneg_left (h k q) (wn k)

theorem tail_le (wn : 0 ≤ w) (b : Bdd f) {N : ℕ} {u : ℕ → ℝ} (s : Summable u)
    (q : ∀ k, vol w (k+N) f ≤ u k) :
    ∑' k, vol w (k+N) f ≤ ∑' k, u k :=
  ((summable_nat_add_iff N).mpr (summable wn b)).tsum_le_tsum q s

end Poisson
namespace Window
variable {K I : Type} [Fintype K] {w : K → ℝ} {f : Multiset K → ℝ}
  {a h : ℝ} {n : Profile}

structure FreeCap (w : K → ℝ) (f : Multiset K → ℝ) (a h : ℝ) (n : Profile) : Prop where
  idle : f 0 ≤ g0 a h n + n.g0
  single : ∀ k, w k ≠ 0 → f {k} ≤ g1 a h n + n.g1
  many : ∀ x, lives w x → 2 ≤ x.card → f x ≤ -hn a h x.card

theorem free_integral (wn : 0 ≤ w) (eq : size w = a) (b : Bdd f) (p : Prices a h n)
    (cap : FreeCap w f a h n) :
    U w f - birth a/2 ≤ freeScore a h n := by
  subst a
  have v := single_le wn cap.single
  have t : rest w f ≤ -∑' k, freeTerm (size w) h k := by
    rw [← tsum_neg]
    apply tail_le wn b (free_summable (size_nn wn) p).neg
    intro k
    apply (vol_mono (g:=fun _ => -hn (size w) h (k+2)) wn ?_).trans
    · rw [vol_const]
      unfold freeTerm coeff
      exact le_of_eq (by ring)
    intro x hx c
    simpa only [c] using cap.many x hx (by omega)
  rw [pieces wn b]
  unfold freeScore
  linarith [cap.idle]

theorem free_window (P : Window K I) (wn : 0 ≤ w) (eq : size w = a) (b : Bdd f)
    (p : Tests a n) (u : P.unrestricted) (cap : FreeCap w f a (budget a n) n) :
    U w (P.net fun x => f x-P.born w x) ≤ 0 := by
  have e : P.net f = f := funext fun _ => P.net_eq (P.free u _) _
  rw [P.deduct w wn b,e,P.allE u,show len w univ = a from eq]
  exact (free_integral wn eq b p.prices cap).trans p.free

theorem null_window (P : Window K I) (wn : 0 ≤ w) (eq : size w = 0) (b : Bdd f)
    (h : P.unrestricted → f 0 ≤ 0) :
    U w (P.net fun x => f x-P.born w x) ≤ 0 := by
  have l : len w P.E = 0 := le_antisymm ((len_size wn P.E).trans eq.le) (len_nn wn P.E)
  rw [P.deduct w wn b,null_U wn eq,l]
  have z : birth 0 = 0 := by simp [birth,min_eq_left cp.le]
  rw [z,zero_div,sub_zero]
  by_cases q : P.unrestricted
  · rw [P.net_eq (P.idle.mpr q)]
    exact h q
  exact (P.net_zero (mt P.idle.mp q) _).le

#print axioms free_window
end Window
end
end Aloha
