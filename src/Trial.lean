import BinIntegral
import TerminalCells
import Discrete

/-! Extra location and exponential clock for each success cell. The
alternative is sampled even when the clock rings too late. -/
namespace Aloha.Info
open Finset Clock Discrete Real
open scoped Classical
noncomputable section

abbrev Trial (K : Type) (n : ℕ) := K × Option (Fin n)
namespace Cells
variable {J I K : Type} [Fintype J] [Fintype K] (C : Cells J I K)
variable {n : ℕ} {u : ℝ}

def loc (j : J) (k : K) := C.len j k/C.a j
def draw (n : ℕ) (j : J) (z : Trial K n) :=
  C.loc j z.1 * weight (C.a j) z.2
def law (n : ℕ) := joint (C.draw n)
def labelled (i : I) (j : J) (u : ℝ) (z : Trial K n) :=
  C.inside i j z.1 ∧ z.2 ≠ none ∧ time (C.a j) z.2 ≤ u

theorem loc_nn (j : J) (k : K) : 0 ≤ C.loc j k :=
  div_nonneg (C.nn j k) (C.an j).le
theorem loc_one (j : J) : ∑ k, C.loc j k = 1 := by
  unfold loc
  rw [← sum_div]
  exact div_self (C.an j).ne'
theorem draw_nn (j : J) (z : Trial K n) : 0 ≤ C.draw n j z :=
  mul_nonneg (C.loc_nn j z.1) (weight_nn (C.an j) z.2)
theorem draw_one (hn : 0 < n) (j : J) : ∑ z, C.draw n j z = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [draw,← mul_sum,weight_sum _ hn,mul_one,loc_one]
theorem law_nn (x : J → Trial K n) : 0 ≤ C.law n x :=
  prod_nonneg (fun j _ => C.draw_nn j (x j))
theorem law_one (hn : 0 < n) : ∑ x, C.law n x = 1 := by
  rw [law,joint_sum]
  simp [C.draw_one hn]

theorem draw_chosen (x : J → K) (j : J) (i : I) (r : Fin n) :
    pr (C.draw n j) (fun z => C.choose x j z.1 = some i ∧ z.2 = some r) =
      C.q x j i/C.a j*bin (C.a j) n r.val := by
  unfold draw
  rw [pair (C.loc j) (weight (C.a j)) (fun k => C.choose x j k = some i)
    (fun h => h = some r)]
  congr 1
  · simp [pr,loc,q,← sum_div]
  rw [pr_ite]
  simp [weight]

theorem before (j : J) (un : 0 ≤ u) (hn : 0 < n) :
    pr (weight (C.a j)) (fun h : Option (Fin n) => h ≠ none ∧ time (C.a j) h ≤ u) ≤
      1-exp (-C.a j*min u (Normal.clock (C.a j))) := by
  rw [pr_ite,Fintype.sum_option]
  simpa [weight,time] using below (C.an j) un hn

theorem quiet (x : J → K) (i : I) (j : J) (un : 0 ≤ u) (hn : 0 < n) :
    (C.race x i).quiet j u ≤ pr (C.draw n j) (fun z => ¬ C.labelled i j u z) := by
  rw [pr_not,C.draw_one hn]
  apply sub_le_sub_left
  unfold labelled draw
  rw [pair (C.loc j) (weight (C.a j)) (C.inside i j)
    (fun h => h ≠ none ∧ time (C.a j) h ≤ u)]
  have l : pr (C.loc j) (C.inside i j) = C.overlap i j/C.a j := by
    simp [pr,loc,overlap,← sum_div]
  rw [l]
  exact mul_le_mul_of_nonneg_left (C.before j un hn)
    (div_nonneg (C.overlap_nn i j) (C.an j).le)

#print axioms quiet
end Cells
end
end Aloha.Info
