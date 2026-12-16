import RoleLimits

/-! All payments left after comparison of the insertion integrals.
Pair creation and the raw step score are handled separately. -/
namespace Aloha.Frame
open Geometry Finset Poisson Time Price Pricing Graph
open scoped Classical
noncomputable section

variable {P K : Type} [Fintype K] [Fintype P] {t : ℕ} {A : Frame P K t}
  {q r : Role P t} {i j : ℕ} {u v y d e : P} {z x : Multiset K}

variable {J I : Type} {W : Reference.Word K J I}


variable (A)
abbrev crossFee := A.tape.crossBill t A.w A.n A.z
abbrev lengths := A.tape.lengths A.w
abbrev grossAt := gross A.H A.lengths t
abbrev counterFee := partnerCharge A.H t
abbrev provisionAt := provision A.H A.lengths t

def slotCost (W : Reference.Word K J I) :=
  A.tape.direct t A.wn A.n A.z + A.tape.soloBill t W A.w A.z +
  A.fixed + A.crossFee + A.restoredCost + A.counterFee + A.provisionAt - A.grossAt

variable {A}
theorem fixed_collision (c : 2 ≤ arity A.H t) : A.fixed = 0 := by
  apply if_neg
  rintro ⟨q⟩
  have := q.property.1.small
  omega

theorem fixed_special (w : A.Valid) (h : Single A.H t u) (n : ¬Fresh A.H t u) :
    A.fixed ≤ A.n.gs := by
  have g : A.special := ⟨_,h.hit,n⟩
  rw [fixed,if_pos g]
  split
  · exact le_rfl
  exact w.2.2.2.verified.basic.gs_nn

theorem fixed_special_off (w : A.Valid) (h : Single A.H t u) (n : ¬Fresh A.H t u)
    (g : Multiple A.H t u ∨ ∀ d, Earlier A.H t u d → Delivered A.H t d) : A.fixed = 0 := by
  apply if_neg
  rintro ⟨q⟩
  obtain ⟨y,d,s,a,b,c,_⟩ := player_pair w ⟨_,h.hit,n⟩ q
  obtain rfl := h.unique s
  exact g.elim a (fun e => c (e d b))

omit [Fintype K] in
theorem provision_off (n : arity A.H t ≠ 3) : A.provisionAt = 0 :=
  if_neg (by rintro ⟨_,_,_,g⟩; exact n g.arity)

theorem cross_other (a : arity A.H t ≠ 2) (b : arity A.H t ≠ 3) : A.crossFee = 0 :=
  Tape.cross_off (by rwa [Tape.count_history]) (by rwa [Tape.count_history])

theorem many_cost (w : A.Valid) (c : 4 ≤ arity A.H t) : A.slotCost W = 0 := by
  have n : arity A.H t ≠ 2 := by omega
  have g : arity A.H t ≠ 3 := by omega
  rw [slotCost,bill_total w,fixed_collision (by omega),cross_other n g,restored_not_pair n,
    counterFee,outside_charge (by omega) n,provision_off g,grossAt,gross_no_pair n]
  simp [bill_many w c]

theorem pair_cost (w : A.Valid) (h : Time.Pair A.H t u v) : A.slotCost W =
    A.regularBill W u + A.regularBill W v + A.crossFee + A.restoredCost + A.counterFee -
      A.grossAt := by
  rw [slotCost,bill_total w,(pair_set.mp h).2,sum_pair h.ne,fixed_collision h.arity.ge,
    provision_off (by rw [h.arity]; decide),add_zero,add_zero]

theorem single_cost (w : A.Valid) (h : Single A.H t u) :
    A.slotCost W = A.regularBill W u + A.fixed + A.counterFee := by
  have n : arity A.H t ≠ 2 := by rw [h.arity]; decide
  have g : arity A.H t ≠ 3 := by rw [h.arity]; decide
  rw [slotCost,bill_total w,single_set.mp h,sum_singleton,cross_other n g,restored_not_pair n,
    provision_off g,grossAt,gross_no_pair n]
  ring

theorem idle_cost (w : A.Valid) (c : arity A.H t = 0) : A.slotCost W ≤ A.n.g0 := by
  have n : arity A.H t ≠ 2 := by omega
  have g : arity A.H t ≠ 3 := by omega
  have l : people A.H t = ∅ := card_eq_zero.mp c
  have f : ¬A.special := by
    rintro ⟨y,a,_⟩
    exact notMem_empty _ (l ▸ person.mpr a)
  rw [slotCost,bill_total w,l,sum_empty,cross_other n g,restored_not_pair n,
    counterFee,outside_charge (by omega) n,provision_off g,grossAt,gross_no_pair n]
  simp only [zero_add,add_zero,sub_zero,fixed,if_neg f,tag,c,branch]
  split
  · exact le_rfl
  exact w.2.2.2.verified.basic.g0_nn

theorem free_cost (w : A.Valid) (h : Single A.H t u) (f : Fresh A.H t u) :
    A.slotCost W ≤ A.n.g1 := by
  have x : ¬A.special := by
    rintro ⟨y,a,b⟩
    exact b (((h y).mp a).symm ▸ f)
  have g : ¬Multiple A.H t u := fun l => l.notFresh f
  have n : ¬PaidAt A.H t := fun k => g (k.partners h).1
  rw [single_cost w h,bill_fresh f,counterFee,h.charge,if_neg g,if_neg n,
    zero_add,add_zero,add_zero,fixed,if_neg x,tag,h.arity]
  split
  · exact le_rfl
  exact w.2.2.2.verified.basic.g1_nn

#print axioms idle_cost
#print axioms free_cost
#print axioms pair_cost
#print axioms many_cost

end
end Aloha.Frame
