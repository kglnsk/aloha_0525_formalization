import Compensated

/-! Compare the actual costs on a labelled path with the common
unlabelled majorant. The payoff from directed assignments is kept
as a separate summand for the change of label positions. -/
namespace Aloha.Frame
open Geometry Finset Poisson Time Price Pricing Graph
open scoped Classical
noncomputable section

variable {P K : Type} [Fintype K] [Fintype P] {t : ℕ} {A : Frame P K t}
  {q r : Role P t} {i j : ℕ} {u v y d e : P} {z x : Multiset K}

variable {J I : Type} {W : Reference.Word K J I}


abbrev balance (A : Frame P K t) := A.counterFee + fundedCost A.H A.lengths t

variable [Schedule]

def actualStep (A : Frame P K t) (W : Reference.Word K J I) :=
  W.stepScore A.w A.B A.z - M +
    (A.tape.debit t A.w A.z + A.tape.soloDebit t A.w A.z - W.newPairs A.w A.B A.z) +
    A.balance

theorem real_step (v : A.Valid) (n : A.n = A.tape.rowAt t A.w) (l : lives A.w A.z)
    (W : Reference.Word K J I) :
    A.actualStep W ≤ A.tape.compensated t A.wn W A.z + A.sent := by
  have a := full_rows v n
  have b := crossing_le v l
  have c := v.2.1.second_charge v.1
  have e := A.tape.credit_le_pick t A.w A.loc
  have f := Tape.label_le A
  change A.tape.secondBill t A.z ≤ secondCost A.H t at c
  change depositCost A.H A.lengths t ≤ pick (A.tape.refund t A.w) A.z at e
  rw [labelCost] at f
  change A.fixed + A.counterFee + A.provisionAt - A.grossAt ≤ _ at f
  rw [actualStep,balance,fundedCost,adjustment,Tape.compensated,Tape.scored,if_pos v.2.2.1,
    Tape.finalBill,Tape.fixedTerms,Tape.gap,if_pos v.2.2.1,← n,sent,if_pos v]
  unfold provisionAt grossAt at f
  unfold B
  linarith only [a,b,c,e,f]

#print axioms real_step

end
end Aloha.Frame
