import BitDigits
import PackedDigits
import PackedOps
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Soundness on the entire closed unit square, also at all four
vertices. We group equal powers before inspecting their signs. -/
namespace Aloha.Bern
open Finset
noncomputable section

def basis (x y : ℝ) (a : Pack) (k : ℕ) :=
  weight x y a.dx a.dy (k%stride) (k/stride)
def limit (a : Pack) := a.dx+stride*a.dy+1

variable {a : Pack} {x y r : ℝ}

theorem basis_nn (x0 : 0 ≤ x) (x1 : x ≤ 1) (y0 : 0 ≤ y) (y1 : y ≤ 1) (a : Pack) (k : ℕ) :
    0 ≤ basis x y a k := by
  have := sub_nonneg.mpr x1
  have := sub_nonneg.mpr y1
  unfold basis weight
  positivity

theorem single (x y : ℝ) (d : a.dx < stride) (u : Term) (h : inside a u) :
    value x y a.dx a.dy u = ∑ k ∈ range (limit a), (digit k u:ℝ)*basis x y a k := by
  have bound : index u < limit a := by unfold limit index stride; unfold inside at h; omega
  have l : index u % stride = u.i := by unfold index stride; unfold inside at h; unfold stride at d; omega
  have r : index u / stride = u.j := by unfold index stride; unfold inside at h; unfold stride at d; omega
  rw [sum_eq_single_of_mem (index u) (mem_range.mpr bound)]
  · simp [digit,basis,value,l,r]
  · intro j _ ne
    simp [digit,Ne.symm ne]

theorem group (x y : ℝ) (d : a.dx < stride) {L : List Term}
    (h : ∀ u ∈ L, inside a u) :
    (L.map (value x y a.dx a.dy)).sum =
      ∑ k ∈ range (limit a), (coeff L k:ℝ)*basis x y a k := by
  induction L with
  | nil => simp [coeff]
  | cons u us ih =>
    rw [List.map_cons,List.sum_cons,single x y d u (h u List.mem_cons_self),
      ih (fun v hv => h v (List.mem_cons_of_mem u hv))]
    simp only [coeff,List.map_cons,List.sum_cons,Int.cast_add,add_mul,sum_add_distrib]

theorem Represents.nonnegative (h : Represents x y a r)
    (x0 : 0 ≤ x) (x1 : x ≤ 1) (y0 : 0 ≤ y) (y1 : y ≤ 1) (ok : nonneg a = true) :
    0 ≤ r := by
  obtain ⟨de,L,hu,c,b,v⟩ := h
  simp only [nonneg,Bool.and_eq_true,decide_eq_true_eq] at ok
  rcases ok with ⟨⟨d,m,z⟩,s⟩
  have u : (a.z.toNat:ℤ) = rest L 0 := by rw [rest0,c,Int.toNat_of_nonneg z]
  have e := digits (L:=L) (b.trans_lt m) 0 u (maskSound s)
  apply nonneg_of_mul_nonneg_right _ (show (0:ℝ) < a.den by positivity)
  rw [← v,group x y d hu]
  apply sum_nonneg
  intro k hk
  apply mul_nonneg _ (basis_nn x0 x1 y0 y1 a k)
  exact_mod_cast (e k (Nat.zero_le _) (by simpa only [zero_add,limit] using mem_range.mp hk))

theorem Represents.nonpositive (h : Represents x y a r)
    (x0 : 0 ≤ x) (x1 : x ≤ 1) (y0 : 0 ≤ y) (y1 : y ≤ 1) (ok : check a = true) :
    r ≤ 0 := neg_nonneg.mp (h.neg.nonnegative x0 x1 y0 y1 ok)

#print axioms Represents.nonpositive
end
end Aloha.Bern
