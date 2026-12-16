import UniformSup

/-! A common charge on an unlabelled cloud. First remove the
label-independent terms from the supremum. The exact restoring
integral is bounded separately in every labelling. -/
namespace Aloha.Tape
open Geometry Finset Poisson Time Price Pricing
open scoped Classical
noncomputable section

variable {K J I : Type} [Fintype K] {D : Tape K} {t : ℕ} {w : K → ℝ}
  {W : Reference.Word K J I} {x z : Multiset K} {d e k l : K} {n : Profile}

variable [Schedule] {wn : 0 ≤ w}

variable (D t)

abbrev insideWeights (w : K → ℝ) := part w (D.ask t)
abbrev rowAt (w : K → ℝ) := Schedule.row (D.length t w)
abbrev capAt (w : K → ℝ) := Scalar.budget (D.length t w) (D.rowAt t w)

abbrev widthAt (w : K → ℝ) (W : Reference.Word K J I) (z : Multiset K) :=
  len (D.insideWeights t w) (W.window z).E

abbrev breadth (w : K → ℝ) (z : Multiset K) (k l : K) :=
  len (D.insideWeights t w) (D.wing t z k l)

abbrev baseAt (w : K → ℝ) (W : Reference.Word K J I) (z : Multiset K) :=
  singleBase (D.length t w) (D.widthAt t w W z) (D.capAt t w) (D.rowAt t w)

def fixedTerms (wn : 0 ≤ w) (W : Reference.Word K J I) (x : Multiset K) :=
  D.direct t wn (D.rowAt t w) x + D.soloBill t W w x +
    D.crossBill t w (D.rowAt t w) x + D.restored t w x

def finalBill (wn : 0 ≤ w) (W : Reference.Word K J I) (x : Multiset K) :=
  D.fixedTerms t wn W x + D.labelSup t wn (D.rowAt t w) x

def scored (wn : 0 ≤ w) (W : Reference.Word K J I) (x : Multiset K) :=
  W.stepScore w (D.ask t) x - M + if 0 < D.length t w then D.finalBill t wn W x else 0

abbrev sliceScore (wn : 0 ≤ w) (W : Reference.Word K J I) (z x : Multiset K) :=
  D.scored t wn W (z+x)

variable {D t}

omit [Schedule] in
theorem size_inside (c : D.Clean (t+1)) (w : K → ℝ) :
    size (D.insideWeights t w) = D.length t w :=
  (part_size _ _).trans (D.length_eq t c w).symm

theorem finalBill_bdd (c : D.Clean (t+1)) (wn : 0 ≤ w) (h : 0 < D.length t w)
    (W : Reference.Word K J I) : Bdd (D.finalBill t wn W) :=
  ((((D.direct_bdd t wn c h).add (D.solo_bill_bdd t W wn)).add
    (D.crossBill_bdd t wn (D.rowAt t w))).add (D.restored_bounded t w)).add
    (D.labelSup_bdd t wn (D.rowAt t w))

theorem scored_bdd (c : D.Clean (t+1)) (wn : 0 ≤ w) (W : Reference.Word K J I) :
    Bdd (D.scored t wn W) := by
  apply Bdd.add ((W.step_bdd w (D.ask t)).sub (bdd_const _))
  by_cases a : 0 < D.length t w
  · simp only [if_pos a]
    exact finalBill_bdd c wn a W
  simp only [if_neg a]
  exact bdd_const _

def AllCost (D : Tape K) (t : ℕ) (wn : 0 ≤ w) (W : Reference.Word K J I)
    (z x : Multiset K) (r : ℝ) :=
  ∀ (P : Type) [Fintype P] (loc : P → K),
    let A := D.frame t wn (D.rowAt t w) loc
    A.Parts z x → A.Valid → A.slotCost W ≤ r

theorem finalBill_le {r : ℝ} (m : D.Matches t (z+x)) (c : D.Clean (t+1))
    (h : 0 < D.length t w) (a : Poisson.count (D.ask t) z = 0)
    (l : Within (D.ask t) x) (q : D.AllCost t wn W z x r) :
    D.finalBill t wn W (z+x) ≤ r := by
  rw [finalBill,add_comm,← le_sub_iff_add_le]
  apply labelSup_le
  intro P fin loc e
  let A := D.frame t wn (D.rowAt t w) loc
  have g : A.z = z+x := e
  have b := q P loc ⟨a,l,g⟩ ⟨c,g.symm ▸ m,h,(Schedule.tests _ h).prices⟩
  rw [le_sub_iff_add_le,← g]
  change A.labelCost + (A.tape.direct t A.wn A.n A.z + A.tape.soloBill t W A.w A.z +
    A.crossFee + A.tape.restored t A.w A.z) ≤ r
  change A.slotCost W ≤ r at b
  rw [Frame.slotCost] at b
  rw [Frame.labelCost]
  linarith only [b,restored_le A]

#print axioms scored_bdd
#print axioms finalBill_le

end
end Aloha.Tape
