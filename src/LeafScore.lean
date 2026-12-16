import LeafTrue

/-! On a success, recompute the admissible length from the true
exterior, keeping all other cells fixed. -/
namespace Aloha.Reference.Word
open Finset Poisson Discrete Info Real Price Normal
open scoped Classical
noncomputable section

variable {K J I : Type} [Fintype K] [Fintype J] {w : K → ℝ} {P : Word K J I}

def positions (P : Word K J I) (x : Multiset K) (j : J) :=
  univ.filter (fun k : K => P.Open (k ::ₘ x.filter (· ∉ P.success j)))
def width (P : Word K J I) (w : K → ℝ) (x : Multiset K) (j : J) :=
  ∑ k ∈ P.positions x j, part w (P.success j) k
def information [Fintype I] (P : Word K J I) (w : K → ℝ) (x : Multiset K) :=
  P.d+(∑ j, gain (size (part w (P.success j)))
    (size (part w (P.success j))-P.width w x j)) -
    ∑ i, payment (size (part w (P.collisions i)))

omit [Fintype J] in
theorem width_range (wn : 0 ≤ w) (P : Word K J I) (x : Multiset K) (j : J) :
    0 ≤ P.width w x j ∧ P.width w x j ≤ size (part w (P.success j)) :=
  ⟨sum_nonneg (fun k _ => part_nn wn _ k),
   sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun k _ _ => part_nn wn _ k)⟩

omit [Fintype K] [Fintype J] in
theorem filter_sum (s : Finset J) (p : K → Prop) [DecidablePred p] (x : J → K) :
    (∑ j ∈ s, ({x j} : Multiset K)).filter p =
      ∑ j ∈ s, ({x j} : Multiset K).filter p := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih => rw [sum_insert hj,Multiset.filter_add,sum_insert hj,ih]

omit [Fintype K] in
theorem one_change (s : P.Separated) (x : J → K) (ok : ∀ j, x j ∈ P.success j) (j : J) (k : K) :
    k ::ₘ (∑ l, ({x l} : Multiset K)).filter (· ∉ P.success j) =
      ∑ l, {Function.update x j k l} := by
  rw [filter_sum,← add_sum_erase _ _ (mem_univ j),
    ← add_sum_erase _ (fun l => ({Function.update x j k l} : Multiset K)) (mem_univ j),
    Function.update_self,Multiset.filter_eq_nil.mpr
      (show ∀ l ∈ ({x j} : Multiset K), ¬ l ∉ P.success j by simpa using ok j),
    zero_add,Multiset.singleton_add]
  congr 1
  refine sum_congr rfl fun l hl => ?_
  have ne := (mem_erase.mp hl).1
  rw [Function.update_of_ne ne]
  exact Multiset.filter_eq_self.mpr (by simpa using disjoint_left.mp (s.2 l j ne) (ok l))

theorem same_length (s : P.Separated) (h : P.Over w) (wn : 0 ≤ w) (x : J → K)
    (q : joint (cells s h wn).loc x ≠ 0) (j : J) :
    P.width w (∑ l, {x l}) j = (cells s h wn).b x j := by
  have ok (l : J) : x l ∈ P.success l := by
    have d := prod_ne_zero_iff.mp q l (mem_univ _)
    by_contra v
    exact d (by simp [Cells.loc,cells,part,v])
  unfold width positions Cells.b
  apply sum_congr _ (fun _ _ => rfl)
  ext k
  simp only [mem_filter,mem_univ,true_and,Cells.Possible,one_change s x ok,counted s h wn]

variable [Fintype I]

theorem same_information (s : P.Separated) (h : P.Over w) (wn : 0 ≤ w) (x : J → K)
    (q : joint (cells s h wn).loc x ≠ 0) :
    P.information w (∑ l, {x l}) = P.d+(cells s h wn).change x := by
  unfold information Cells.change
  simp_rw [same_length s h wn x q]
  rw [add_sub_assoc]
  rfl

theorem bounded (P : Word K J I) (w : K → ℝ) : Bdd (P.information w) := by
  let f := fun T : J → Finset K => P.d+(∑ j, gain (size (part w (P.success j)))
    (size (part w (P.success j))- ∑ k ∈ T j, part w (P.success j) k)) -
    ∑ i, payment (size (part w (P.collisions i)))
  obtain ⟨t,b⟩ := Finite.exists_max (fun t => |f t|)
  exact ⟨_,abs_nonneg _,fun x => b (P.positions x)⟩

#print axioms same_information
end
end Aloha.Reference.Word
