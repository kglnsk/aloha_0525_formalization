import Population
import ScoreReduction

/-! Evaluation of the residual at the root and the resulting uniform
estimate, valid for every finite tree and every nonnegative intensity. -/
namespace Aloha.Reference.Tree
open Finset Poisson Time Price
open scoped Classical
noncomputable section

variable {K J I X : Type} [Fintype K] [Schedule] {w : K → ℝ} {wn : 0 ≤ w}
  {D : Tape K} {W : Word K J I} {S : Finset K} {t : ℕ}
  {T L B R : Tree K} {x : Multiset K}
variable {n : ℕ}

theorem allowance_mean (wn : 0 ≤ w) (h : T.legal w actualWeights (Word.empty K)) (n : ℕ) :
    (Word.empty K).integral w (T.allowance wn n) ≤
      tailRate * (n * (1 - T.p w actualWeights)) := by
  let Q := Word.empty K
  have g : Q.integral w (fun _ => 1) = 1 := by
    rw [Word.initial,U_const,one_mul,Real.exp_neg,inv_mul_cancel₀ (Real.exp_pos _).ne']
  have c : Q.integral w T.finished = T.p w actualWeights := by rw [p_eq wn,Word.initial]
  have k : Bdd (fun x => 1 - T.finished x) := (bdd_const 1).sub T.finished_bdd
  unfold allowance
  rw [Word.integral_plus _ _ wn (total_bdd wn (Tape.initial_prefix K) h)
      ((bdd_const _).mul ((bdd_const _).mul k)),
    Word.integral_scale,Word.integral_scale,
    Word.integral_minus _ wn (bdd_const 1) T.finished_bdd,g,c]
  exact add_le_of_nonpos_left (total_le wn (Tape.initial_prefix K) h)

theorem estimate (wn : 0 ≤ w) (d : T.atMost n)
    (h : T.legal w actualWeights (Word.empty K)) :
    T.raw w (Word.empty K) ≤ M * T.time w + tailRate * (n * (1 - T.p w actualWeights)) := by
  have a := (population_mean wn h d).trans (allowance_mean wn h n)
  rw [atRoot,raw_mean wn (Tape.initial_prefix K) h] at a
  exact sub_le_iff_le_add'.mp a

end
end Aloha.Reference.Tree

namespace Aloha.Reference

theorem finite_estimate [Schedule] : FiniteEstimate Price.tailRate :=
  fun {_} _ _ wn _ _ d h => Tree.estimate wn d h

#print axioms finite_estimate
end Aloha.Reference
