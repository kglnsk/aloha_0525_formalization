import Flow

/-! At the root, there is no prefix restriction and every labelled
configuration contributes once. -/
namespace Aloha.Reference.Tree
open Finset Poisson Time Price
open scoped Classical
noncomputable section

variable {K J I X : Type} [Fintype K] [Schedule] {w : K → ℝ} {wn : 0 ≤ w}
  {D : Tape K} {W : Word K J I} {S : Finset K} {t : ℕ}
  {T L B R : Tree K} {x : Multiset K}

theorem flow_le (P : Type) [Fintype P] (wn : 0 ≤ w) (p : D.Prefix t W)
    (h : T.legal w actualWeights W) : weighted w W (T.flow (P:=P) wn W D t) ≤ 0 := by
  induction T generalizing J I D t with
  | omitLeaf | done =>
    change weighted w W (fun _ : P → K => 0) ≤ 0
    simp [weighted]
  | ask S l m r il im ir =>
    obtain ⟨f,a,q,y⟩ := h
    rw [flow,visit]
    dsimp only
    rw [weighted_add,weighted_branch]
    exact add_nonpos (Tape.transfer_le P (p.at_node S False) (D.record_stop _ _ _) wn)
      (add_nonpos (add_nonpos (il (p.quiet f w) a) (im (p.deliver f w) q))
        (ir (p.collide f w) y))

omit [Fintype K] [Schedule] in
theorem empty_true (x : Multiset K) : (Word.empty K).TrueWord x := by
  simp [Word.empty,Word.TrueWord,Word.Cleared,Word.Open,Poisson.count]

theorem root_flow (P : Type) [Fintype P] (wn : 0 ≤ w)
    (h : T.legal w actualWeights (Word.empty K)) :
    (∑ loc : P → K, iid w loc * T.flow wn (Word.empty K) (Tape.start K) 0 loc) ≤ 0 := by
  simpa only [weighted,if_pos (empty_true _)] using flow_le P wn (Tape.initial_prefix K) h

#print axioms root_flow
end
end Aloha.Reference.Tree
