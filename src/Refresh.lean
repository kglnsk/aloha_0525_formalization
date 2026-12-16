import Discrete
import SuccessKernel

/-! Resampling one coordinate in a finite independent product. -/
namespace Aloha.Discrete
open Finset
open scoped Classical
noncomputable section

variable {J L K : Type} [Fintype J] [Fintype L]

def resample (j : J) (z : (J → L) × L) := (Function.update z.1 j z.2,z.1 j)

omit [Fintype J] [Fintype L] in
theorem twice (j : J) (z : (J → L) × L) : resample j (resample j z) = z := by
  simp [resample,Function.update_idem]

omit [Fintype L] in
theorem balanced (p : J → L → ℝ) (j : J) (x : J → L) (y : L) :
    joint p (Function.update x j y)*p j (x j) = joint p x*p j y := by
  unfold joint
  rw [← mul_prod_erase _ _ (mem_univ j),← mul_prod_erase _
    (fun k => p k (x k)) (mem_univ j),Function.update_self]
  have e : (∏ k ∈ univ.erase j, p k (Function.update x j y k)) =
      ∏ k ∈ univ.erase j, p k (x k) :=
    prod_congr rfl fun k hk => by rw [Function.update_of_ne (mem_erase.mp hk).1]
  rw [e]
  ring

theorem refresh (p : J → L → ℝ) (j : J) (h : ∑ l, p j l = 1) (f : (J → L) → ℝ) :
    (∑ x, joint p x*f x) = ∑ x, joint p x * ∑ y, p j y*f (Function.update x j y) := by
  let e : (J → L) × L ≃ (J → L) × L :=
    ⟨resample j,resample j,twice j,twice j⟩
  have t := (e.sum_comp (fun z => joint p z.1 * p j z.2 * f z.1)).symm
  simp only [Fintype.sum_prod_type,e,Equiv.coe_fn_mk,resample,balanced] at t
  rw [show (∑ x, joint p x*f x) = ∑ x, ∑ y, joint p x*p j y*f x from by
    simp [← sum_mul,← mul_sum,h],t]
  simp only [mul_assoc, mul_sum]

def ensemble (p : J → L → ℝ) (m : J → L → Multiset K) (s : Finset J)
    (f : Multiset K → ℝ) := ∑ x, joint p x*f (∑ j ∈ s, m j (x j))

theorem enlarge (p : J → L → ℝ) (m : J → L → Multiset K) (s : Finset J)
    {j : J} (hj : j ∉ s) (h : ∑ l, p j l = 1) (f : Multiset K → ℝ) :
    ensemble p m (insert j s) f =
      ensemble p m s (fun a => ∑ y, p j y * f (a + m j y)) := by
  unfold ensemble
  rw [refresh p j h]
  refine sum_congr rfl fun x _ => ?_
  congr 1
  refine sum_congr rfl fun y _ => ?_
  rw [sum_insert hj,Function.update_self,add_comm]
  have t : (∑ i ∈ s, m i (Function.update x j y i)) = ∑ i ∈ s, m i (x i) :=
    sum_congr rfl fun i hi => by rw [Function.update_of_ne (show i ≠ j from fun u => hj (u ▸ hi))]
  rw [t]

#print axioms enlarge
end
end Aloha.Discrete
