import SlotCost

/-! Exact cost of a triple at a prefix with no empty exterior
collision. If an insertion is possible then the two newly inserted
labels are nonfresh. -/
namespace Aloha.Frame
open Geometry Finset Poisson Time Price Pricing Graph
open scoped Classical
noncomputable section

variable {P K : Type} [Fintype K] [Fintype P] {t : ℕ} {A : Frame P K t}
  {q r : Role P t} {i j : ℕ} {u v y d e : P} {z x : Multiset K}

variable {J I : Type} {W : Reference.Word K J I}


theorem triple_cost (w : A.Valid) (h : Time.Triple A.H t u v y) :
    A.slotCost W = (∑ d ∈ people A.H t, A.joined d) + A.crossFee +
      allocation A.H A.lengths t := by
  have n : arity A.H t ≠ 2 := by rw [h.arity]; decide
  have a : arity A.H t ≠ 1 := by rw [h.arity]; decide
  have g : WasTriple A.H t := ⟨_,_,_,h⟩
  rw [slotCost,bill_total w,fixed_collision (h.arity.ge.trans' (by decide)),restored_not_pair n,
    counterFee,outside_charge a n,provisionAt,provision,if_pos g,grossAt,gross_no_pair n]
  simp only [bill_triple w h.arity,add_zero,sub_zero]

theorem allocation_le (w : A.Valid) : allocation A.H A.lengths t ≤ upper A.a := by
  have a : A.lengths t = A.a := length_at w
  rw [allocation,a]
  split
  · have g := (initial_range A.a).1.trans (initial_range A.a).2
    exact le_trans (b:=beta) (by split <;> norm_num [cfree,cold,J,xi,delta,phi,beta]) g
  split
  · exact (initial_range _).2
  have s : 0 ≤ nu := by norm_num [nu,phi,J,xi,delta]
  unfold upper
  split_ifs <;> linarith [mupos]

namespace Parts
variable (s : A.Parts z x) (w : A.Valid) (c : A.tape.covered t z)
include s w c

theorem not_closed : ¬Closed A.H t := by
  rintro ⟨i,l,_,_,a,b,p⟩
  exact s.no_pair w.2.1 c a b ⟨i,l,p⟩

theorem no_first (u : P) : A.joined u = 0 :=
  Role.per_off _ _ _ (fun _ q _ => s.not_closed w c q.closed)

theorem triple_open (h : Time.Triple A.H t u v y) :
    A.slotCost W = A.crossFee + allocation A.H A.lengths t := by
  rw [triple_cost w h,sum_eq_zero (fun d _ => s.no_first w c d),zero_add]

theorem triple_discount (h : Time.Triple A.H t u v y) (a : Fresh A.H t v) (b : Fresh A.H t y) :
    A.slotCost W = initial A.a := by
  have r : Discount A.H t := ⟨v,y,h.mid,h.right,h.bc,a,b⟩
  rw [s.triple_open w c h,crossFee,s.triple_two h b a,zero_add,
    allocationDisc (s.not_closed w c) r,show A.lengths t = A.a from length_at w]

theorem triple_single (h : Time.Triple A.H t u v y) (b : Fresh A.H t y) :
    A.slotCost W ≤ upper A.a + A.n.G1/2 := by
  rw [s.triple_open w c h,add_comm]
  exact add_le_add (allocation_le w) (s.triple_one w.2.2.2.verified.basic h b)

theorem triple_some (h : Time.Triple A.H t u v y) (b : AnyFresh A.H t) :
    A.slotCost W ≤ upper A.a + A.n.G1/2 := by
  obtain ⟨d,r,f⟩ := b
  rcases (h.mem d).mp r with rfl|rfl|rfl
  · exact s.triple_single w c h.cycle f
  · exact s.triple_single w c h.swap f
  exact s.triple_single w c h f

theorem triple_none (h : Time.Triple A.H t u v y) (b : ¬AnyFresh A.H t) :
    A.slotCost W = A.crossFee + beta := by
  have e : ¬Discount A.H t := fun ⟨d,_,r,_,_,fr,_⟩ => b ⟨d,r,fr⟩
  rw [s.triple_open w c h,allocation,if_neg (s.not_closed w c),if_neg e,if_neg b]

#print axioms triple_none
#print axioms triple_discount
end Parts

end
end Aloha.Frame
