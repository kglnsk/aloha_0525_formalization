import ChronologicalTable

/-! Move the region filter across the ordered sum. These identities
are pointwise, including configurations of zero Poisson probability. -/
namespace Aloha.Poisson
open Geometry Finset Reference Reference.Word
open scoped Classical
noncomputable section

variable {K P : Type}

theorem filtered_pick (A : K → Prop) [DecidablePred A] (f : K → Multiset K → ℝ)
    (x : Multiset K) :
    pick f (x.filter A) = pick (fun k y => if A k then f k (y.filter A) else 0) x := by
  induction x using Multiset.induction_on generalizing f with
  | empty => simp
  | cons k x ih =>
    rw [pick_cons,Multiset.filter_cons]
    by_cases q : A k
    · simp only [if_pos q,Multiset.singleton_add,pick_cons,ih,Multiset.filter_cons]
    simp only [if_neg q,zero_add,ih,Multiset.filter_cons]

theorem filtered_pairs (A : K → Prop) [DecidablePred A] (f : K → K → Multiset K → ℝ)
    (x : Multiset K) : pairs f (x.filter A) =
      pairs (fun k j y => if A k ∧ A j then f k j (y.filter A) else 0) x := by
  rw [pairs,pairs,filtered_pick]
  apply pick_congr
  intro k _
  by_cases q : A k
  · simp only [q,true_and,if_true,filtered_pick]
  simp only [q,false_and,if_false,pick_constant,mul_zero]

theorem hidden_pairs (A : Finset K) (f : Multiset K → K → K → Multiset K → ℝ)
    (x : Multiset K) :
    hidden A (fun y => pairs (f y)) x =
      pairs (fun k j z => if k ∈ A ∧ j ∈ A then f (before A z) k j (after A z) else 0) x := by
  rw [Word.hidden,after,filtered_pairs,pairs,pairs]
  apply pick_congr
  intro k hk
  apply pick_congr
  intro j hj
  by_cases q : k ∈ A ∧ j ∈ A
  · have eq : before A x = before A ((x.erase k).erase j) := by
      conv_lhs => rw [← Multiset.cons_erase hk,← Multiset.cons_erase hj]
      simp [before,q.1,q.2]
    simp [q,eq,after]
  simp only [if_neg q]

def others [Fintype P] (loc : P → K) (a b : P) :=
  cloud ((univ.erase a).erase b) loc

theorem others_eq [Fintype P] (loc : P → K) {a b : P} (d : a ≠ b) :
    loc a ::ₘ loc b ::ₘ others loc a b = cloud univ loc := by
  rw [others,cloud_cons loc (mem_erase.mpr ⟨d.symm,mem_univ _⟩),cloud_cons loc (mem_univ _)]

theorem others_swap [Fintype P] (loc : P → K) (a b : P) : others loc a b = others loc b a := by
  unfold others
  rw [Finset.erase_right_comm]

theorem pair_cloud [Fintype P] (loc : P → K) (f : K → K → Multiset K → ℝ) :
    pairs f (cloud univ loc) =
      ∑ a, ∑ b ∈ univ.erase a, f (loc a) (loc b) (others loc a b) :=
  cloud_pairs _ _ _

#print axioms hidden_pairs
end
end Aloha.Poisson
