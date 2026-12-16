import NullDebit

/-! No new offer, withdrawal or payment is needed at an empty slot.
The pathwise bound therefore holds at all query lengths. -/
namespace Aloha.Time
open Finset Price
open scoped Classical
noncomputable section

theorem idle_funding {P : Type} [Fintype P] {H : History P} {t : ℕ}
    (a : arity H t = 0) (L : ℕ → ℝ) : fundedCost H L t = 0 := by
  have v : provision H L t = 0 := if_neg (by
    rintro ⟨_,_,_,p⟩
    have := p.arity
    omega)
  have f : firstCost H t = 0 := by
    unfold firstCost due
    apply sum_eq_zero
    intro k _
    apply if_neg
    rintro ⟨_,_,q⟩
    have := q.single.arity
    omega
  have s : secondCost H t = 0 := by
    unfold secondCost due
    apply sum_eq_zero
    intro k _
    apply if_neg
    rintro ⟨_,_,_,q⟩
    have := q.single.arity
    omega
  have d : depositCost H L t = 0 := by
    rw [deposit_credits]
    apply sum_eq_zero
    intro x _
    refine le_antisymm ?_ (credit_nn _ _ _ _)
    rw [credit]
    apply add_nonpos
    · apply increase_le le_rfl
      intro i y b e h _
      have := h.first.1.arity
      omega
    apply supplement_le le_rfl
    intro i y b h _ _
    have := h.pair.arity
    omega
  rw [fundedCost,adjustment,v,d,f,s,gross_no_pair (by omega : arity H t ≠ 2)]
  ring

end
end Aloha.Time

namespace Aloha.Frame
open Geometry Finset Poisson Time Price Pricing Graph
open scoped Classical
noncomputable section

variable {P K : Type} [Fintype K] [Fintype P] {t : ℕ} {A : Frame P K t}
  {q r : Role P t} {i j : ℕ} {u v y d e : P} {z x : Multiset K}

variable {J I : Type} {W : Reference.Word K J I}


variable [Schedule]

theorem real_null (c : A.tape.Clean (t+1)) (m : A.tape.Matches t A.z)
    (h : A.a = 0) (l : lives A.w A.z) (W : Reference.Word K J I) :
    A.actualStep W = A.tape.compensated t A.wn W A.z + A.sent := by
  have a : len A.w A.B = 0 := (A.tape.length_eq t c A.w).symm.trans h
  have q := count_null A.wn a l
  have v : arity A.H t = 0 := (A.tape.count_history A.loc t).symm.trans q
  have e : ¬A.Valid := fun r => r.2.2.1.ne' h
  have n : ¬0 < A.tape.length t A.w := fun g => g.ne' h
  rw [actualStep,balance,counterFee,outside_charge (by omega : arity A.H t ≠ 1) (by omega),
    idle_funding v,Tape.null_debit c A.wn h m q,Tape.null_solo A.wn a q,
    Tape.compensated,Tape.scored,if_neg n,sent,if_neg e]
  simp only [B,if_neg n,add_zero,zero_add,sub_eq_add_neg]

theorem step_bound (c : A.tape.Clean (t+1)) (m : A.tape.Matches t A.z)
    (n : A.n = A.tape.rowAt t A.w) (l : lives A.w A.z) (W : Reference.Word K J I) :
    A.actualStep W ≤ A.tape.compensated t A.wn W A.z + A.sent := by
  have a : 0 ≤ A.a := len_nn (part_nn A.wn _) _
  rcases a.eq_or_lt with h|h
  · exact (real_null c m h.symm l W).le
  have b : Scalar.Prices A.a A.limit A.n := by
    unfold limit
    rw [n]
    exact (Schedule.tests _ h).prices
  exact real_step ⟨c,m,h,b⟩ n l W

#print axioms real_null
#print axioms step_bound

end
end Aloha.Frame
