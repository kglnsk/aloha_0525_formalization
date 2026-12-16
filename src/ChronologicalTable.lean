import PublicTape

/-! The local Mecke comparison at the actual chronological indices.
It is also valid at prefixes with no earlier collision. -/
namespace Aloha.Tape
open Geometry Finset Poisson Reference
open scoped Classical
noncomputable section

variable {K I J : Type} [Fintype K] (D : Tape K) (t : ℕ) {w : K → ℝ} (wn : 0 ≤ w)

def lossAt (w : K → ℝ) (i : ℕ) :=
  Word.hidden (D.U t) fun y x => (D.journal t y).loss (D.ask t) i (part w (D.U t)) x

def paymentAt [Schedule] (i : ℕ) :=
  Word.hidden (D.U t) fun y x => if len (part w (D.U t)) (D.ask t) = 0 then 0 else
    (D.journal t y).payment (D.ask t) i (part_nn wn (D.U t))
      (Schedule.row (len (part w (D.U t)) (D.ask t))) x

def debit (w : K → ℝ) (z : Multiset K) := ∑ i ∈ range t, D.lossAt t w i z
def table [Schedule] (z : Multiset K) := ∑ i ∈ range t, D.paymentAt t wn i z

theorem lossAt_bdd (w : K → ℝ) (i : ℕ) : Bdd (D.lossAt t w i) := by
  obtain ⟨B,h,p⟩ := Log.loss_bound (D.ask t) i (part w (D.U t))
  exact ⟨_,h,fun _ => p _ _⟩

theorem paymentAt_bdd [Schedule] (i : ℕ) : Bdd (D.paymentAt t wn i) := by
  obtain ⟨B,h,p⟩ := Log.payment_bound (D.ask t) i (part_nn wn (D.U t))
    (Schedule.row (len (part w (D.U t)) (D.ask t)))
  refine ⟨_,h,fun z => ?_⟩
  simp only [paymentAt,Word.hidden]
  split
  · rwa [abs_zero]
  apply p

theorem bdd_sum {L X : Type} (s : Finset L) {g : L → X → ℝ} (b : ∀ i, Bdd (g i)) :
    Bdd (fun x => ∑ i ∈ s, g i x) := by
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using (bdd_const (A:=X) 0)
  | @insert i s h ih =>
    simp only [sum_insert h]
    exact (b i).add ih

theorem debit_bdd (w : K → ℝ) : Bdd (D.debit t w) :=
  bdd_sum (range t) (D.lossAt_bdd t w)

theorem table_bdd [Schedule] : Bdd (D.table t wn) :=
  bdd_sum (range t) (D.paymentAt_bdd t wn)

variable [Schedule] {D t} {P : Word K J I}

theorem Represents.one (p : D.Represents t P) (i : ℕ) :
    P.integral w (D.lossAt t w i) ≤ P.integral w (D.paymentAt t wn i) := by
  refine Word.compare wn p.region (D.lossAt_bdd t w i) (D.paymentAt_bdd t wn i) ?_
  intro y _ _
  have g (x : Multiset K) : ind P.Open (y+x) = ind (D.journal t y).holds x := by
    simp [ind,p.opens]
  simp_rw [g]
  rcases (len_nn (part_nn wn (D.U t)) (D.ask t)).eq_or_lt with r|r
  · simp only [if_pos r.symm,mul_zero,U_const,zero_mul]
    exact ((D.journal t y).null_loss (part_nn wn (D.U t)) i r.symm).le
  simp only [if_neg r.ne']
  exact (D.journal t y).table (D.ask t) i (part_nn wn (D.U t)) r

theorem Represents.local (p : D.Represents t P) :
    P.integral w (D.debit t w) ≤ P.integral w (D.table t wn) := by
  unfold debit table
  rw [P.integral_sum _ _ (D.lossAt_bdd t w) wn,P.integral_sum _ _ (D.paymentAt_bdd t wn) wn]
  exact sum_le_sum fun i _ => p.one wn i

#print axioms Represents.local
end
end Aloha.Tape
