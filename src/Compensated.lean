import IntegralGap

/-! A bounded majorant with nonpositive mean before the changes of
variables. When the query has zero length it uses only the raw step. -/
namespace Aloha.Tape
open Geometry Finset Poisson Time Price Pricing
open scoped Classical
noncomputable section

variable {K J I : Type} [Fintype K] {D : Tape K} {t : ℕ} {w : K → ℝ}
  {W : Reference.Word K J I} {x z : Multiset K} {d e k l : K}

variable [Schedule] {wn : 0 ≤ w}

def compensated (D : Tape K) (t : ℕ) (wn : 0 ≤ w) (W : Reference.Word K J I)
    (x : Multiset K) :=
  D.scored t wn W x - W.newPairs w (D.ask t) x +
    if 0 < D.length t w then D.gap t wn W x else 0

theorem compensated_bdd (c : D.Clean (t+1)) (wn : 0 ≤ w) (W : Reference.Word K J I) :
    Bdd (D.compensated t wn W) :=
  ((scored_bdd c wn W).sub (W.newPairs_bdd w (D.ask t))).add
    ((D.gap_bdd t wn W).ite (bdd_const _) (fun _ => 0 < D.length t w))

theorem Represents.compensated_integral (p : D.Represents t W)
    (cat : D.Catalog t W) (f : W.Fresh (D.ask t)) (wn : 0 ≤ w) :
    W.integral w (D.compensated t wn W) ≤ 0 := by
  have c := p.clean_next f
  have b := (scored_bdd c wn W).sub (W.newPairs_bdd w (D.ask t))
  have a := p.scored_integral wn cat f
  unfold compensated
  by_cases q : 0 < D.length t w
  · simp only [if_pos q]
    rw [W.integral_plus w wn b (D.gap_bdd t wn W)]
    exact add_nonpos a (p.gap_nonpos c wn)
  simpa only [if_neg q,add_zero] using a

#print axioms Represents.compensated_integral

end
end Aloha.Tape
