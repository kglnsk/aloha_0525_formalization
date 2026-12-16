import TerminalTotals

/-! Explicit bounds on incomplete subtrees. In these inequalities
p is the true probability of an included terminal word, and D the
corresponding first moment of its success count. -/
namespace Aloha.Reference.Tree
open Finset Poisson Real Price Normal
noncomputable section

variable {K : Type} [Fintype K] (w : K → ℝ) (W : Weights) (t : Tree K)

def p := t.run w W (fun P => P.probability w)
def D := t.run w W (fun P => P.delivered w)
def info := t.run w W (fun P => P.info w)
def score := t.run w W (fun P => P.value w)

theorem p_le (wn : 0 ≤ w) : t.p w W ≤ 1 := by
  have g := t.leaves w W wn (f:=fun _ => 1) (bdd_const 1) (fun _ => zero_le_one)
  rw [U_const,one_mul,exp_neg,inv_mul_cancel₀ (exp_pos _).ne'] at g
  exact g

theorem missing (wn : 0 ≤ w) (h : t.legal w W (Word.empty K)) (L : ℕ) :
    partialMean (size w) L - L*(1-t.p w W) ≤ t.D w W := by
  have r := ((mono w W h (fun P => L*P.probability w + (-1)*P.delivered w)
    (fun P => P.integral w (gap L))
    (fun P s u => by rw [neg_one_mul,← sub_eq_add_neg]; exact Word.gap_at_completion s u wn L)).trans
    (t.leaves w W wn (gap_bdd L) (gap_nn L))).trans (gap_bound wn L)
  rw [linear] at r
  unfold p D
  linarith only [r]

theorem info_le (wn : 0 ≤ w) (h : t.legal w W (Word.empty K)) :
    (1-(lam-1)*size w)*t.p w W + log lam*t.D w W+t.info w W ≤ 1 := by
  have q := (mono w W h (fun P => (1-(lam-1)*size w)*P.probability w +
    log lam*P.delivered w+P.info w) (fun P => P.contribution w)
      (fun P _ _ => (P.identity wn).le)).trans (t.information wn W h)
  rw [add,linear] at q
  exact q

theorem score_bound (wn : 0 ≤ w) (h : t.legal w W (Word.empty K)) :
    (1+omegaP*kappa-alpha)*t.D w W + alpha*size w*t.p w W-omegaP*t.info w W ≤
      t.score w W := by
  have q := mono w W h (fun P =>
    (1+omegaP*kappa-alpha)*P.delivered w + alpha*size w*P.probability w + (-omegaP)*P.info w)
    (fun P => P.value w)
    (fun P s u => by rw [neg_mul,← sub_eq_add_neg]; exact (Word.cost s u wn).ge)
  rw [add,linear,scale,neg_mul,← sub_eq_add_neg] at q
  exact q

def c₁ := 1-alpha+omegaP*(lam-1)
def c₀ (A : ℝ) := alpha*A+omegaP*(1-(lam-1)*A)

theorem cpos : 0 < c₁ := by norm_num [c₁,alpha,omegaP,lam]

theorem score_leaves (wn : 0 ≤ w) (h : t.legal w W (Word.empty K)) (L : ℕ) :
    c₀ (size w)*t.p w W + c₁*(partialMean (size w) L - L*(1-t.p w W))-omegaP ≤
      t.score w W := by
  have q := mul_le_mul_of_nonneg_left (t.missing w W wn h L) cpos.le
  have r := mul_le_mul_of_nonneg_left (t.info_le w W wn h)
    (by norm_num [omegaP] : 0 ≤ omegaP)
  have z := t.score_bound w W wn h
  unfold c₀ c₁ kappa at *
  linarith only [q,r,z]

#print axioms info_le
#print axioms score_leaves
end
end Aloha.Reference.Tree
