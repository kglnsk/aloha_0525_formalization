import SurvivorMoves

/-! Inside and outside integrals of the one-dimensional price. -/
namespace Aloha
open Geometry Finset Poisson Time Price Shape
open scoped Classical
noncomputable section

namespace Geometry
variable {K : Type} [Fintype K] {w : K → ℝ} {S B : Finset K}

theorem sum_on (S : Finset K) (g : K → ℝ) (z : ∀ k, k ∉ S → g k = 0) :
    ∑ k, g k = ∑ k ∈ S, g k := (sum_subset (subset_univ _) (fun k _ n => z k n)).symm

omit [Fintype K] in
theorem sum_cut (w : K → ℝ) (S B : Finset K) :
    (∑ l ∈ S, w l * (survivorRate (len w S) -
      if l ∈ B then 0 else survivorRate (len w (S \ B)))) =
    survivor (len w (S \ B) + len w (S ∩ B)) - survivor (len w (S \ B)) := by
  have e (k : K) : w k * (if k ∈ B then 0 else survivorRate (len w (S \ B))) =
      if k ∉ B then w k * survivorRate (len w (S \ B)) else 0 := by
    by_cases h : k ∈ B <;> simp [h]
  simp only [mul_sub,sum_sub_distrib,e]
  rw [← sum_filter,← sum_mul,← sum_mul,← len_parts]
  have z : S.filter (· ∉ B) = S \ B := by ext; simp
  rw [z]
  exact congrArg₂ (· - ·) (Box.survivor_eq (len w S)) (Box.survivor_eq (len w (S \ B)))

theorem sum_low (wn : 0 ≤ w) {g : K → ℝ} {M : ℝ} (n : ∀ k, k ∉ S ∩ B → g k = 0)
    (h : ∀ k ∈ S ∩ B, M ≤ g k) :
    len w (S ∩ B)*M ≤ ∑ k, w k * g k := by
  rw [sum_on (S ∩ B) _ (fun k a => by rw [n k a,mul_zero]),len,sum_mul]
  exact sum_le_sum fun k a => mul_le_mul_of_nonneg_left (h k a) (wn k)

end Geometry
namespace Tape
variable {K J I : Type} [Fintype K] (D : Tape K) (t i : ℕ) (W : Reference.Word K J I)
  (w : K → ℝ)

def soloPaid (k l : K) (x : Multiset K) :=
  if D.alone t i k l x ∧ l ∈ D.ask t ∧ Poisson.count (D.ask t) x ≤ 1 then
    if Poisson.count (D.ask t) x = 0 then survivorRate (W.newWidth w (D.ask t) (k ::ₘ l ::ₘ x))
    else solo
  else 0

def insertFund (k l : K) (x : Multiset K) :=
  if D.alone t i k l x ∧ l ∈ D.ask t ∧ Poisson.count (D.ask t) x = 0 then
    len w (D.soloSet t i x \ D.ask t) * (solo/rad)
  else 0

def soloBill (z : Multiset K) := ∑ i ∈ range t, pairs (D.soloPaid t i W w) z
def insertBill (z : Multiset K) := ∑ i ∈ range t, pairs (D.insertFund t i w) z

variable {w D t i W} {k l : K} {x : Multiset K}

theorem solo_paid_range (wn : 0 ≤ w) (k l : K) (x : Multiset K) :
    0 ≤ D.soloPaid t i W w k l x ∧ D.soloPaid t i W w k l x ≤ solo := by
  rw [soloPaid,W.width_eq]
  split_ifs
  · exact rate_range (len_nn (part_nn wn _) _)
  · exact ⟨sp.le,le_rfl⟩
  exact ⟨le_rfl,sp.le⟩

theorem insert_range (wn : 0 ≤ w) (k l : K) (x : Multiset K) :
    0 ≤ D.insertFund t i w k l x ∧ D.insertFund t i w k l x ≤ len w univ * (solo/rad) := by
  have q := div_nonneg sp.le rp.le
  unfold insertFund
  split
  · exact ⟨mul_nonneg (len_nn wn _) q,mul_le_mul_of_nonneg_right
      (len_le wn (subset_univ _)) q⟩
  exact ⟨le_rfl,mul_nonneg (len_nn wn _) q⟩

theorem paid_bdd (D : Tape K) (t i : ℕ) (W : Reference.Word K J I) (wn : 0 ≤ w) :
    Bdd (pairs (D.soloPaid t i W w)) := by
  refine pairs_bdd (S:=D.ask i) sp.le (solo_paid_range wn) ?_
  intro k j x h
  by_contra v
  exact h (if_neg fun e => v e.1.two)

theorem insert_bdd (D : Tape K) (t i : ℕ) (wn : 0 ≤ w) :
    Bdd (pairs (D.insertFund t i w)) := by
  refine pairs_bdd (S:=D.ask i) (mul_nonneg (len_nn wn _) (div_nonneg sp.le rp.le))
    (insert_range wn) ?_
  intro k j x h
  by_contra v
  exact h (if_neg fun e => v e.1.two)

theorem solo_bill_bdd (D : Tape K) (t : ℕ) (W : Reference.Word K J I) (wn : 0 ≤ w) :
    Bdd (D.soloBill t W w) := Bdd.sum_fin _ fun j _ => D.paid_bdd t j W wn

theorem insert_bill_bdd (D : Tape K) (t : ℕ) (wn : 0 ≤ w) :
    Bdd (D.insertBill t w) := Bdd.sum_fin _ fun j _ => D.insert_bdd t j wn

#print axioms solo_bill_bdd
end Tape
end
end Aloha
