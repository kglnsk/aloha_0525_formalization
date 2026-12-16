import Requirements
import PairCount
import ScalarModel

/-! Payment at creation. The order counts occurrences, including the case
where both packets fall in one atom. The second packet must suffice by itself. -/
namespace Aloha
open Geometry Finset Poisson Shape Price
open scoped Classical
noncomputable section

namespace Poisson
variable {K : Type}

theorem count_bound (S : Finset K) (x : Multiset K) : count S x ≤ x.card :=
  Multiset.card_le_card (Multiset.filter_le _ _)

theorem no_hit {S : Finset K} {x : Multiset K} (h : ¬meets S x) : count S x = 0 := by
  simp [meets] at h
  exact Multiset.card_eq_zero.mpr (Multiset.filter_eq_nil.mpr h)

variable [Fintype K]

theorem vol_count (w : K → ℝ) (S : Finset K) (n : ℕ) :
    vol w (n+1) (fun x => (count S x : ℝ)) = len w S * coeff (size w) n := by
  simp_rw [← pick_mass]
  rw [vol_pick]
  simp only [vol_const]
  rw [len,sum_mul]
  simp [mul_ite,ite_mul]

end Poisson
namespace Window
variable {K I : Type} [Fintype K] (P : Window K I) (w : K → ℝ)

def born (x : Multiset K) :=
  if x.card = 2 then (Poisson.count P.E x : ℝ) * value (len w P.E) (size w) 0 else 0

theorem born_two (k j : K) :
    P.born w (k ::ₘ {j}) =
      (if P.accepts {j} then value (len w P.E) (size w) 0 else 0) +
      (if P.accepts {k} then value (len w P.E) (size w) 0 else 0) := by
  change P.born w (k ::ₘ j ::ₘ 0) = _
  simp only [born,count_one,count_zero,P.memE]
  by_cases q : P.accepts {j} <;> by_cases t : P.accepts {k} <;>
    simp [q,t,two_mul]

theorem born_bdd (wn : 0 ≤ w) : Bdd (P.born w) := by
  refine ⟨delta,dp.le,fun x => ?_⟩
  unfold born
  split
  · rename_i h
    obtain ⟨s,t⟩ := valueRange (len_nn wn P.E) (len_size wn P.E) (le_refl 0)
    have l : (Poisson.count P.E x : ℝ) ≤ 2 := by
      exact_mod_cast (count_bound P.E x).trans h.le
    rw [abs_of_nonneg (by positivity)]
    exact (mul_le_mul l t s (by norm_num)).trans (by linarith)
  simp [dp.le]

theorem born_supported : P.net (P.born w) = P.born w := by
  funext x
  by_cases h : meets P.E x
  · exact P.net_eq (P.includes h) _
  simp [net,born,no_hit h]

theorem birth_mass (wn : 0 ≤ w) :
    U w (P.born w) = Scalar.birth (len w P.E)/2 := by
  unfold born
  rw [fixed_n wn]
  simp_rw [mul_comm _ (value _ _ _),vol_mul]
  rw [vol_count w P.E 1]
  have h := Box.cancel (d:=0) (len_nn wn P.E) (len_size wn P.E)
  rw [f0] at h
  simp only [coeff,pow_one,Nat.factorial_one,Nat.cast_one,div_one,Scalar.birth]
  exact (by ring : _ = size w * len w P.E * value (len w P.E) (size w) 0).trans h

theorem deduct (wn : 0 ≤ w) {f : Multiset K → ℝ} (b : Bdd f) :
    U w (P.net fun x => f x-P.born w x) = U w (P.net f) - Scalar.birth (len w P.E)/2 := by
  have e : P.net (fun x => f x-P.born w x) = fun x => P.net f x-P.net (P.born w) x := by
    funext x
    simp [net,mul_sub]
  rw [e,P.born_supported,U_minus wn (P.net_bdd b) (P.born_bdd w wn),P.birth_mass w wn]

#print axioms deduct
end Window
end
end Aloha
