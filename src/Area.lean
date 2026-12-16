import MeckeIntegral

/-! Elementary area identities. The coordinates integrate packet
positions independently, so the entire Cartesian product is used. -/
namespace Aloha.Geometry
open Finset Poisson
open scoped Classical
noncomputable section

variable {K : Type} {w : K → ℝ} {S T R D A B : Finset K}

def len (w : K → ℝ) (S : Finset K) := ∑ k ∈ S, w k

def area (w : K → ℝ) (R S : Finset K) (f : K → K → ℝ) :=
  ∑ k ∈ R, w k*(∑ j ∈ S, w j*f k j)

theorem len_nn (wn : 0 ≤ w) (S : Finset K) : 0 ≤ len w S :=
  sum_nonneg fun k _ => wn k

theorem len_le (wn : 0 ≤ w) (q : S ⊆ T) : len w S ≤ len w T :=
  sum_le_sum_of_subset_of_nonneg q (fun k _ _ => wn k)

theorem len_parts (w : K → ℝ) (S B : Finset K) :
    len w S = len w (S \ B) + len w (S ∩ B) := by
  have p : S \ B ∪ S ∩ B = S := by ext; simp; tauto
  have q : Disjoint (S \ B) (S ∩ B) :=
    disjoint_left.mpr fun k a b => (mem_sdiff.mp a).2 (mem_inter.mp b).2
  exact (congrArg (fun T => ∑ k ∈ T, w k) p.symm).trans (sum_union q)

theorem len_diff (w : K → ℝ) (q : S ⊆ T) : len w (T \ S) = len w T-len w S := by
  rw [eq_sub_iff_add_eq]
  exact sum_sdiff q

theorem area_const (w : K → ℝ) (R S : Finset K) (v : ℝ) :
    area w R S (fun _ _ => v) = len w R * len w S * v := by
  simp_rw [area,← sum_mul,len,mul_assoc]

theorem area_mono (wn : 0 ≤ w) {f g : K → K → ℝ}
    (h : ∀ k ∈ R, ∀ j ∈ S, f k j ≤ g k j) : area w R S f ≤ area w R S g :=
  sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
    (sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (h k hk j hj) (wn j)) (wn k)

theorem area_eq {f g : K → K → ℝ}
    (h : ∀ k ∈ R, ∀ j ∈ S, f k j = g k j) : area w R S f = area w R S g := by
  exact sum_congr rfl fun k hk => congrArg (w k * ·)
    (sum_congr rfl fun j hj => congrArg (w j * ·) (h k hk j hj))

theorem area_add (w : K → ℝ) (R S : Finset K) (f g : K → K → ℝ) :
    area w R S (fun k j => f k j+g k j) = area w R S f + area w R S g := by
  simp only [area,mul_add,sum_add_distrib]

theorem area_sub (w : K → ℝ) (R S : Finset K) (f g : K → K → ℝ) :
    area w R S (fun k j => f k j-g k j) = area w R S f - area w R S g := by
  simp only [area,mul_sub,sum_sub_distrib]

def onRect (A B : Finset K) (f : K → K → ℝ) (k j : K) :=
  if k ∈ A ∧ j ∈ B then f k j else 0

theorem area_inter (w : K → ℝ) (R S A B : Finset K) (f : K → K → ℝ) :
    area w R S (onRect A B f) = area w (R ∩ A) (S ∩ B) f := by
  rw [show R ∩ A = R.filter (· ∈ A) by ext; simp,
    show S ∩ B = S.filter (· ∈ B) by ext; simp,area,area,sum_filter]
  refine sum_congr rfl fun k _ => ?_
  by_cases q : k ∈ A <;> simp [onRect,q,sum_filter,mul_ite]

theorem area_rectangle (w : K → ℝ) (a : A ⊆ R) (b : B ⊆ S) (v : ℝ) :
    area w R S (onRect A B (fun _ _ => v)) = len w A * len w B * v := by
  rw [area_inter,inter_eq_right.mpr a,inter_eq_right.mpr b,area_const]

theorem area_all [Fintype K] (w : K → ℝ) (R S : Finset K) (f : K → K → ℝ) :
    (∑ k, w k * (∑ j, w j * onRect R S f k j)) = area w R S f := by
  simpa only [univ_inter,area] using area_inter w univ univ R S f

end
end Aloha.Geometry
