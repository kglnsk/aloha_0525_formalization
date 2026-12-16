import WordCells
import Candidates
namespace Aloha.Reference.Word
open Finset Poisson Discrete Info Real Price
open scoped Classical
noncomputable section

variable {K J I : Type} [Fintype K] [Fintype J] {w : K → ℝ} {P : Word K J I}

def family (s : P.Separated) (h : P.Over w) (wn : 0 ≤ w) :
    Family K J (ListCell K) True where
  S := P.success
  w := fun j => rate (part w (P.success j))
  p := (cells s h wn).both
  m := fun _ => bundle
  H := fun j => lam*size (part w (P.success j))
  ker := fun j => kernel (size (part w (P.success j)))
  disj := s.2
  support := fun _ _ z => by by_contra q; exact z (by simp [rate,part,q])
  wn := fun _ => rate_nn (part_nn wn _)
  pn := (cells s h wn).both_nn
  total := (cells s h wn).both_one
  hn := fun j => (mul_pos Normal.lam_pos (h.2 j)).le
  kn := fun j => kernel_nn (h.2 j).le
  kb := fun j => bdd_byCount _ _ _ (fun n => n)
  cell := by
    intro j f b r
    rw [Cells.local_both]
    exact success_lower (rate_nn (part_nn wn _)) (h.2 j) (rate_size _) (ref_ratio s h wn j)
      (r trivial) b

omit [Fintype K] [Fintype J] in
theorem hits_sum (S : Finset K) (f : J → Multiset K) (s : Finset J) :
    Poisson.count S (∑ j ∈ s, f j) = ∑ j ∈ s, Poisson.count S (f j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih => rw [sum_insert hj,sum_insert hj,count_add,ih]

theorem counted (s : P.Separated) (h : P.Over w) (wn : 0 ≤ w) (x : J → K) :
    (cells s h wn).Good x ↔ P.Open (∑ j, {x j}) := by
  unfold Cells.Good Open
  refine forall_congr' fun i => ?_
  rw [hits_sum]
  have e (j : J) : Poisson.count (P.collisions i) {x j} =
      if x j ∈ P.collisions i then 1 else 0 := by
    by_cases v : x j ∈ P.collisions i <;> simp [Poisson.count,Multiset.filter_singleton,v]
  simp_rw [e]
  rw [sum_boole,Nat.cast_id]
  have q : (cells s h wn).hits x i = univ.filter (fun j => x j ∈ P.collisions i) := by
    ext; simp [cells]
  rw [q]

theorem accepted (s : P.Separated) (h : P.Over w) (wn : 0 ≤ w) (x : J → ListCell K)
    (q : ((cells s h wn).labelSet (unpack x)).Nonempty) :
    P.Open (∑ j, bundle (x j)) := by
  obtain ⟨e,he⟩ := q
  let y := fun j => pick (x j).1 (x j).2 (e j)
  have f : (cells s h wn).Good y := Bits.feasible_iff.mp he
  have g := (counted s h wn y).mp f
  have l : ∑ j, ({y j} : Multiset K) ≤ ∑ j, bundle (x j) :=
    sum_le_sum fun j _ => contains (x j) (e j)
  exact fun i => (g i).trans (Multiset.card_le_card (Multiset.filter_le_filter _ l))

theorem extra_le (s : P.Separated) (h : P.Over w) (wn : 0 ≤ w) :
    (cells s h wn).possibleMass 1 ≤
    ensemble (cells s h wn).both (fun _ => bundle) univ (ind P.Open) := by
  rw [Cells.possibleMass,pr_ite,← unpack.sum_comp]
  refine sum_le_sum fun x _ => ?_
  rw [← Cells.prob_both]
  have l := (cells s h wn).prob_nn (unpack x)
  rw [← Cells.prob_both] at l
  by_cases q : ((cells s h wn).labelSet (unpack x)).Nonempty
  · rw [if_pos q,ind,if_pos (accepted s h wn x q),mul_one]
  rw [if_neg q]
  exact mul_nonneg l (ind_nn _ _)

omit [Fintype K] [Fintype J] in
theorem rising (P : Word K J I) : Rising (ind P.Open) := by
  intro x y
  by_cases q : P.Open x
  · simp [ind,q,P.increasing x y q]
  rw [ind,if_neg q]
  exact ind_nn _ _

theorem lower (s : P.Separated) (h : P.Over w) (wn : 0 ≤ w) :
    exp P.d * (∏ j, lam*size (part w (P.success j))) * (cells s h wn).possibleMass 1 ≤
      P.mass w := by
  have m := (family s h wn).many univ (Bdd.indicator P.Open) (fun _ => P.rising)
  have z := mul_le_mul_of_nonneg_left (extra_le s h wn)
    (prod_nonneg (s:=univ) (fun j _ => (mul_pos Normal.lam_pos (h.2 j)).le))
  rw [mul_assoc]
  apply le_trans (mul_le_mul_of_nonneg_left (z.trans m) (exp_pos P.d).le)
  change exp P.d * U (∑ j, rate (part w (P.success j))) _ ≤ _
  rw [projection_ref s h,← discard_idle,← U_mul]
  apply le_of_eq (U_congr (rate_nn wn) _)
  intro x _
  unfold factor clearedWeight
  simp only [mul_assoc]
  rfl

#print axioms lower
end
end Aloha.Reference.Word
