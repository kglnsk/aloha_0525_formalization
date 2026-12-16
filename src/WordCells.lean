import Products
import TerminalGain

/-! Reduction of a terminal prefix to its success cells. A single
finite partition can serve every word in a finite subtree. -/
namespace Aloha.Poisson
open Finset
open scoped Classical
noncomputable section

variable {K : Type} [Fintype K]

theorem discard_idle (w : K → ℝ) (S : Finset K) (f : Multiset K → ℝ) :
    U w (fun x => ind (fun y => count S y = 0) x*f x) = U (outside w (· ∈ S)) f := by
  refine tsum_congr fun n => ?_
  induction n generalizing f with
  | zero => simp [vol,ind]
  | succ n ih =>
    rw [vol,vol]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    have e (x : Multiset K) : count S (k ::ₘ x) = (if k ∈ S then 1 else 0)+count S x := by
      by_cases h : k ∈ S <;> simp [count,h,add_comm]
    by_cases q : k ∈ S
    · have h (x : Multiset K) : ind (fun y => count S y = 0) (k ::ₘ x) * f (k ::ₘ x) = 0 := by
        simp [ind,e,q]
      simp_rw [h,vol_const]
      simp [outside,q]
    have h (x : Multiset K) : ind (fun y => count S y = 0) (k ::ₘ x) =
        ind (fun y => count S y = 0) x := by simp [ind,e,q]
    simp_rw [h,ih (fun x => f (k ::ₘ x))]
    simp [outside,q]

end
end Aloha.Poisson

namespace Aloha.Reference.Word
open Finset Poisson Discrete Info
open scoped Classical
noncomputable section

variable {K J I : Type} [Fintype K] [Fintype J] {w : K → ℝ} {P : Word K J I}

theorem projected (s : P.Separated) (h : P.Over w) (k : K) :
    ∑ j, part w (P.success j) k = outside w (· ∈ P.idle) k := by
  unfold outside
  by_cases q : k ∈ P.idle
  · rw [if_pos q]
    exact sum_eq_zero fun j _ => if_neg (disjoint_left.mp (s.1 j) q)
  rw [if_neg q]
  by_cases n : w k = 0
  · simp [part,n]
  obtain ⟨j,hj⟩ := (h.1 k n).resolve_left q
  rw [sum_eq_single (s:=univ) (f:=fun a => part w (P.success a) k) j (fun l _ hl => if_neg (disjoint_left.mp (s.2 j l (Ne.symm hl)) hj))
    (by simp)]
  exact if_pos hj

theorem projection (s : P.Separated) (h : P.Over w) :
    ∑ j, part w (P.success j) = outside w (· ∈ P.idle) := by
  funext k
  rw [Finset.sum_apply]
  exact projected s h k

theorem projection_ref (s : P.Separated) (h : P.Over w) :
    ∑ j, rate (part w (P.success j)) = outside (rate w) (· ∈ P.idle) := by
  funext k
  rw [Finset.sum_apply]
  simp only [rate,← mul_sum,projected s h]
  by_cases q : k ∈ P.idle <;> simp [outside,rate,q]

theorem disjoint_area (s : P.Separated) (h : P.Over w) (wn : 0 ≤ w) (D : Finset K) :
    ∑ j, ∑ k with k ∈ D, part w (P.success j) k ≤ size (part w D) := by
  rw [sum_comm]
  simp only [projected s h,part_size,filter_mem_eq_inter,univ_inter]
  exact sum_le_sum fun k _ => by
    unfold outside
    split
    · exact wn _
    exact le_rfl

def cells (s : P.Separated) (h : P.Over w) (wn : 0 ≤ w) : Cells J I K where
  len := fun j => part w (P.success j)
  inside := fun i _ k => k ∈ P.collisions i
  d := fun i => size (part w (P.collisions i))
  nn := fun _ => part_nn wn _
  pos := h.2
  area := fun i => by
    apply le_trans _ (disjoint_area s h wn (P.collisions i))
    apply le_of_eq
    refine sum_congr rfl fun j _ => ?_
    apply sum_congr _ (fun _ _ => rfl)
    ext; simp

theorem part_ratio (s : P.Separated) (h : P.Over w) (wn : 0 ≤ w) (j : J) (k : K) :
    part w (P.success j) k =
      size (part w (P.success j)) * (cells s h wn).loc j k := by
  exact (mul_div_cancel₀ _ (h.2 j).ne').symm

theorem ref_ratio (s : P.Separated) (h : P.Over w) (wn : 0 ≤ w) (j : J) (k : K) :
    rate (part w (P.success j)) k =
      size (rate (part w (P.success j))) * (cells s h wn).loc j k := by
  rw [rate_size,mul_assoc,← part_ratio]
  rfl

#print axioms cells
end
end Aloha.Reference.Word
