import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Rates

/-! Elementary sums for finite product measures. All masses are real
numbers and an event can have probability zero. -/
namespace Aloha.Discrete
open Finset
open scoped Classical
noncomputable section

variable {A B J : Type} [Fintype A] [Fintype B] [Fintype J]

def pr (m : A → ℝ) (P : A → Prop) : ℝ := ∑ x with P x, m x
def joint (m : J → A → ℝ) (x : J → A) := ∏ j, m j (x j)

theorem pr_ite (m : A → ℝ) (P : A → Prop) :
    pr m P = ∑ x, if P x then m x else 0 := sum_filter P m
theorem pr_iff {P Q : A → Prop} (h : ∀ a, P a ↔ Q a) (m : A → ℝ) :
    pr m P = pr m Q := by rw [show P = Q by ext; apply h]
theorem pr_nonneg {m : A → ℝ} (mn : ∀ x, 0 ≤ m x) (P : A → Prop) :
    0 ≤ pr m P := sum_nonneg (fun x _ => mn x)
theorem pr_all {m : A → ℝ} {P : A → Prop} (h : ∀ x, P x) : pr m P = ∑ x, m x := by
  simp [pr,h]
theorem pr_not (m : A → ℝ) (P : A → Prop) :
    pr m (fun x => ¬ P x) = (∑ x, m x)-pr m P :=
  by simpa [pr] using eq_sub_of_add_eq' (sum_filter_add_sum_filter_not univ P m)

theorem joint_sum (m : J → A → ℝ) : ∑ x, joint m x = ∏ j, ∑ k, m j k :=
  (Fintype.prod_sum m).symm

theorem rectangle (m : J → A → ℝ) (P : J → A → Prop) :
    pr (joint m) (fun x => ∀ j, P j (x j)) = ∏ j, pr (m j) (P j) := by
  simp_rw [pr_ite]
  rw [Fintype.prod_sum (fun j k => if P j k then m j k else 0)]
  refine sum_congr rfl fun x _ => ?_
  simp [joint,prod_ite_zero]

theorem pair (m : A → ℝ) (n : B → ℝ) (P : A → Prop) (Q : B → Prop) :
    pr (fun x : A × B => m x.1*n x.2) (fun x => P x.1 ∧ Q x.2) = pr m P * pr n Q := by
  simp_rw [pr_ite]
  rw [Fintype.sum_prod_type,sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun y _ => by by_cases h : P x <;> simp [h,mul_ite]

theorem combine {m : A → ℝ} (nonneg : ∀ a, 0 ≤ m a)
    {Q : A → Prop} {P : B → A → Prop}
    (sub : ∀ i x, P i x → Q x) (single : ∀ i k x, P i x → P k x → i = k) :
    ∑ i, pr m (P i) ≤ pr m Q := by
  simp_rw [pr_ite]
  rw [sum_comm]
  refine sum_le_sum fun x _ => ?_
  by_cases h : ∃ i, P i x
  · obtain ⟨i,h⟩ := h
    rw [sum_eq_single i (fun k _ hn => if_neg (fun p => hn (single k i x p h)))
      (by simp),if_pos h,if_pos (sub i x h)]
  push Not at h
  simp [h]
  split <;> first | exact nonneg _ | exact le_rfl

theorem push {f : A → B} {m : A → ℝ} {n : B → ℝ}
    (h : ∀ b, pr m (fun a => f a = b) = n b) (g : B → ℝ) :
    ∑ a, m a*g (f a) = ∑ b, n b*g b := by
  rw [← sum_fiberwise univ f]
  refine sum_congr rfl fun b _ => ?_
  rw [← h,pr,sum_mul]
  exact sum_congr rfl fun a ha => by rw [(mem_filter.mp ha).2]

theorem push_joint {f : J → A → B} {m : J → A → ℝ} {n : J → B → ℝ}
    (h : ∀ j b, pr (m j) (fun a => f j a = b) = n j b) (g : (J → B) → ℝ) :
    ∑ x, joint m x*g (fun j => f j (x j)) = ∑ y, joint n y*g y := by
  refine push (f:=fun (x : J → A) j => f j (x j)) (fun y => ?_) g
  simp_rw [funext_iff]
  rw [rectangle m (fun j a => f j a = y j)]
  exact prod_congr rfl (fun j _ => h j (y j))

#print axioms push_joint
end
end Aloha.Discrete
