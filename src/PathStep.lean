import PathState

/-! The previous record fixes both debits. On the continuing branch
the new flag must agree with the actual multiplicity of the query. -/
namespace Aloha.Tape
open Geometry Finset Poisson Time Price Pricing
open scoped Classical
noncomputable section

variable {K J I : Type} [Fintype K] {D : Tape K} {t : ℕ} {w : K → ℝ}
  {W : Reference.Word K J I} {x z : Multiset K} {d e k l : K}

variable [Schedule] {wn : 0 ≤ w}
variable {P : Type} [Fintype P]
variable {S : Finset K} {b : Prop} {loc : P → K}

namespace Prefix
variable (p : D.Prefix t W) (f : W.Fresh S)
include p f

omit [Schedule] in
theorem asset_step (w : K → ℝ) (truth : W.TrueWord x) (q : b ↔ 2 ≤ Poisson.count S x) :
    D.assets t w x - (D.record t S b).assets (t+1) w x =
      (D.record t S False).debit t w x + (D.record t S False).soloDebit t w x -
        W.newPairs w S x := by
  have m : (D.record t S b).Matches (t+1) x :=
    Matches.succ.mpr ⟨(p.at_node _ _).sound _ truth,by rw [record_now,record_busy]; exact q⟩
  have z := (p.at_node S b).asset_balance w (p.clean f b) m
  have a := D.record_agrees t S b
  have r := a.symm.trans (D.record_agrees t S False)
  have e : (D.record t S b).ask t = (D.record t S False).ask t := by simp
  rw [← a.assets w x, r.debit e, r.soloDebit e, record_now] at z
  exact z

theorem one_step (wn : 0 ≤ w) (truth : W.TrueWord (cloud univ loc))
    (l : lives w (cloud univ loc)) (q : b ↔ 2 ≤ Poisson.count S (cloud univ loc)) :
    W.stepScore w S (cloud univ loc) - M + D.state t wn loc ≤
      (D.record t S False).compensated t wn W (cloud univ loc) +
      (D.record t S False).transfer t wn loc + (D.record t S b).state (t+1) wn loc := by
  let E := D.record t S False
  let x := cloud univ loc
  have a := Frame.step_bound (A := E.chosen t wn loc) (p.clean f False)
    ((p.at_node _ _).sound _ truth) rfl l W
  change W.stepScore w (E.ask t) x - M +
    (E.debit t w x + E.soloDebit t w x - W.newPairs w (E.ask t) x) +
    (E.chosen t wn loc).balance ≤ E.compensated t wn W x + (E.chosen t wn loc).sent at a
  rw [show E.ask t = S from record_now,← p.asset_step f w truth q] at a
  rw [transfer,state_step]
  dsimp only [E,x] at a
  linarith only [a]

#print axioms one_step
end Prefix

end
end Aloha.Tape
