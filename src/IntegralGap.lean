import SlotCaps

/-! Reverse the four comparisons at a visited prefix, keeping the
entire signed correction bounded as a function of the cloud. -/
namespace Aloha.Reference.Word
open Finset Poisson
noncomputable section

theorem integral_minus {K I J : Type} [Fintype K] (W : Word K J I) {w : K → ℝ}
    (wn : 0 ≤ w) {f g : Multiset K → ℝ} (p : Bdd f) (q : Bdd g) :
    W.integral w (fun x => f x-g x) = W.integral w f - W.integral w g := by
  have b := W.integral_plus w wn p ((bdd_const (-1)).mul q)
  rw [W.integral_scale] at b
  simpa only [neg_one_mul,sub_eq_add_neg] using b

end
end Aloha.Reference.Word
namespace Aloha.Tape
open Geometry Finset Poisson Time Price Pricing
open scoped Classical
noncomputable section

variable {K J I : Type} [Fintype K] {D : Tape K} {t : ℕ} {w : K → ℝ}
  {W : Reference.Word K J I} {x z : Multiset K} {d e k l : K}

variable [Schedule] {wn : 0 ≤ w}

def gap (D : Tape K) (t : ℕ) (wn : 0 ≤ w) (W : Reference.Word K J I)
    (x : Multiset K) :=
  (D.debit t w x - D.table t wn x) +
  (D.soloDebit t w x - (D.soloBill t W w x + D.secondBill t x)) +
  (pairs (D.crossSource t w (D.rowAt t w)) x - D.crossBill t w (D.rowAt t w) x) +
  (pick (D.refund t w) x - D.restored t w x)

theorem gap_bdd (D : Tape K) (t : ℕ) (wn : 0 ≤ w) (W : Reference.Word K J I) :
    Bdd (D.gap t wn W) :=
  ((((D.debit_bdd t w).sub (D.table_bdd t wn)).add
    ((D.solo_debit_bdd t wn).sub ((D.solo_bill_bdd t W wn).add (D.second_bill_bdd t)))).add
    ((D.source_total_bdd t wn _).sub (D.crossBill_bdd t wn _))).add
    ((D.refund_total_bdd t w).sub (D.restored_bounded t w))

theorem Represents.gap_nonpos (p : D.Represents t W) (c : D.Clean (t+1)) (wn : 0 ≤ w) :
    W.integral w (D.gap t wn W) ≤ 0 := by
  have a := (D.debit_bdd t w).sub (D.table_bdd t wn)
  have s := (D.solo_bill_bdd t W wn).add (D.second_bill_bdd t)
  have b := (D.solo_debit_bdd t wn).sub s
  have j := D.source_total_bdd t wn (D.rowAt t w)
  have l := D.crossBill_bdd t wn (D.rowAt t w)
  have h := (D.refund_total_bdd t w).sub (D.restored_bounded t w)
  unfold gap
  rw [W.integral_plus w wn ((a.add b).add (j.sub l)) h,W.integral_plus w wn (a.add b) (j.sub l),
    W.integral_plus w wn a b,W.integral_minus wn (D.debit_bdd t w) (D.table_bdd t wn),
    W.integral_minus wn (D.solo_debit_bdd t wn) s,
    W.integral_plus w wn (D.solo_bill_bdd t W wn) (D.second_bill_bdd t),
    W.integral_minus wn j l,W.integral_minus wn (D.refund_total_bdd t w) (D.restored_bounded t w)]
  exact add_nonpos (add_nonpos (add_nonpos (sub_nonpos.mpr (p.local wn))
    (sub_nonpos.mpr (p.survivors_paid c wn))) (sub_nonpos.mpr (p.cross_integral c wn _)))
    (sub_nonpos.mpr (p.refund_integral wn))

#print axioms Represents.gap_nonpos

end
end Aloha.Tape
