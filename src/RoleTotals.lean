import RoleLedger

/-! Exact correspondence with the unlabelled table, before any
pointwise estimates on the four charges. -/
namespace Aloha.Frame
open Geometry Finset Poisson Time Price Pricing Graph
open scoped Classical
noncomputable section

variable {P K : Type} [Fintype K] [Fintype P] {t : ℕ} {A : Frame P K t}
  {q r : Role P t} {i j : ℕ} {u v y d e : P} {z x : Multiset K}

variable {J I : Type} {W : Reference.Word K J I}


theorem first_sum (A : Frame P K t) : (∑ u, A.joined u) =
    Tape.totalRow t (fun i => A.tape.firstRow t i A.n) A.z := by
  rw [joined,Role.per_sum,Role.total]
  refine sum_congr rfl fun q _ => ?_
  split
  · next h => exact h.charge.symm
  next h =>
    simp only [Together,rest] at h
    rw [Role.eval,Tape.firstRow]
    split_ifs <;> first | rfl | tauto

theorem extra_sum (A : Frame P K t) : (∑ u, A.extraBill u) =
    Tape.totalRow t (fun i => A.tape.fourthRow t i) A.z := by
  rw [extraBill,Role.per_sum,Role.total]
  refine sum_congr rfl fun q _ => ?_
  split
  · next h => exact h.cost.symm
  next h =>
    simp only [Excluded,rest] at h
    rw [Role.eval,Tape.fourthRow]
    split_ifs <;> first | rfl | tauto

theorem second_sum (A : Frame P K t) : (∑ u, A.hitBill u) =
    Tape.totalRow t (fun i => A.tape.secondRow t i A.wn A.n) A.z := by
  rw [hitBill,Role.per_sum,Role.total]
  refine sum_congr rfl fun q _ => ?_
  split
  · next h => exact h.cost.symm
  next h =>
    simp only [Separate,rest] at h
    rw [Role.eval,Tape.secondRow]
    split_ifs <;> first | rfl | tauto

theorem alone_sum (v : A.Valid) (W : Reference.Word K J I) :
    (∑ u, A.aloneBill W u) = A.tape.soloBill t W A.w A.z := by
  change _ = Tape.totalRow t (fun i => A.tape.soloPaid t i W A.w) A.z
  rw [aloneBill,Role.per_sum,Role.total]
  refine sum_congr rfl fun q _ => ?_
  split
  · next h => exact (h.cost v W).symm
  next h =>
    simp only [Alone,rest,H,Tape.history,B] at h
    rw [Role.eval,Tape.soloPaid]
    split_ifs <;> first | rfl | tauto

theorem no_participant (v : A.Valid) (h : ¬A.H t u) :
    A.regularBill W u = 0 := by
  have a : A.joined u = 0 := Role.per_off _ _ _ (fun _ q e => h (e ▸ q.hits.1))
  have b : A.extraBill u = 0 := Role.per_off _ _ _ (fun _ q e => h (e ▸ q.hits.2))
  have c : A.hitBill u = 0 := Role.per_off _ _ _ (fun _ q e => h (e ▸ q.hits.1))
  have d : A.aloneBill W u = 0 := Role.per_off _ _ _ (fun _ q e => h (e ▸ (q.hits v).2))
  rw [regularBill,a,b,c,d,add_zero,add_zero,add_zero]

theorem bill_total (v : A.Valid) (W : Reference.Word K J I) :
    A.tape.direct t A.wn A.n A.z + A.tape.soloBill t W A.w A.z =
      ∑ u ∈ people A.H t, A.regularBill W u := by
  rw [sum_subset (f:=A.regularBill W) (subset_univ (people A.H t)) (fun i _ h => no_participant v (mt person.mpr h))]
  simp only [regularBill,sum_add_distrib,first_sum,extra_sum,second_sum,alone_sum v]
  rfl

#print axioms bill_total

end
end Aloha.Frame
