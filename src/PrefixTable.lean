import Condition

/-! All ordered debits at a true public prefix. Sum over the old
collision origins after applying Mecke and the local table.
The partition and the number of old constraints are arbitrary. -/
namespace Aloha
open Finset Poisson Geometry
open scoped Classical
noncomputable section

variable {K : Type} [Fintype K] {w : K → ℝ} {B : Finset K}

theorem Geometry.Log.null_loss (P : Log K) (wn : 0 ≤ w) (i : ℕ) (q : len w B = 0) :
    U w (fun x => ind P.holds x*P.loss B i w x) = 0 := by
  have n (S : Finset K) : len w (S ∩ B) = 0 :=
    le_antisymm ((len_le wn inter_subset_right).trans_eq q) (len_nn wn _)
  have f (D : Box K) (b : Bool) : D.adjusted w B b = 0 := by
    have d : Shape.F 0 (D.e w B + if b then D.l w B + D.left w B else 0) = 0 := by
      simp [Shape.F,Shape.raw,min_eq_left Shape.cp.le]
    rw [Box.adjusted,Shape.drop,show D.u w B = 0 from n _,d,show D.e w B = 0 from n _]
    cases b <;> simp
  change U w (P.total i (P.debit B i w)) = 0
  rw [P.law wn i (P.debit_bdd B i w)]
  have g : P.density w i (P.debit B i w) = fun _ => 0 := by
    funext x
    rw [Log.density]
    split
    · simp only [Log.debit,Box.decrease,byCount]
      split_ifs
      · exact ((P.box i x).integration w B wn false).trans (by rw [f,zero_div])
      · exact ((P.box i x).integration w B wn true).trans (by rw [f,zero_div])
      simp [area]
    rfl
  rw [g,U_const,zero_mul]

namespace Reference.Word

variable {J I : Type} (P : Word K J I) (q : Listing I) (A B : Finset K) (wn : 0 ≤ w)

def pairLoss (w : K → ℝ) (i : ℕ) :=
  hidden A (fun y x => (P.log q y).loss B i (part w A) x)
def pairPayment [Schedule] (i : ℕ) :=
  hidden A (fun y x => if len (part w A) B = 0 then 0 else
    (P.log q y).payment B i (part_nn wn A) (Schedule.row (len (part w A) B)) x)

theorem loss_bdd (w : K → ℝ) (i : ℕ) : Bdd (P.pairLoss q A B w i) := by
  obtain ⟨M,p,l⟩ := Log.loss_bound B i (part w A)
  exact ⟨M,p,fun x => l _ _⟩

theorem payment_bdd [Schedule] (i : ℕ) : Bdd (P.pairPayment q A B wn i) := by
  obtain ⟨M,p,l⟩ := Log.payment_bound B i (part_nn wn A)
    (Schedule.row (len (part w A) B))
  refine ⟨M,p,fun x => ?_⟩
  rw [pairPayment,hidden]
  split
  · rw [abs_zero]; exact p
  apply l

theorem one_origin [Schedule] (h : P.Fresh A) (i : ℕ) :
    P.integral w (P.pairLoss q A B w i) ≤ P.integral w (P.pairPayment q A B wn i) := by
  refine compare wn h (P.loss_bdd q A B w i) (P.payment_bdd q A B wn i) ?_
  intro y _ _
  have g (x : Multiset K) : ind P.Open (y+x) = ind (P.log q y).holds x := by
    simp [ind,P.log_holds q]
  simp_rw [g]
  rcases (len_nn (part_nn wn A) B).eq_or_lt with r|r
  · simp only [if_pos r.symm,mul_zero,U_const,zero_mul]
    exact ((P.log q y).null_loss (part_nn wn A) i r.symm).le
  simp only [if_neg r.ne']
  exact (P.log q y).table B i (part_nn wn A) r

theorem integral_sum {L : Type} (s : Finset L) (g : L → Multiset K → ℝ)
    (b : ∀ i, Bdd (g i)) (wn : 0 ≤ w) :
    P.integral w (fun x => ∑ i ∈ s, g i x) = ∑ i ∈ s, P.integral w (g i) := by
  simp only [integral,mul_sum]
  rw [U_sum wn _ (fun i x => ind P.TrueWord x*g i x)
    (fun i _ => (Bdd.indicator _).mul (b i)),mul_sum]

/-- At every old origin, the debited orders are compared to payments
on actual configurations with the original history. Also covers
queries of zero measure and prefixes of zero probability. -/
theorem local_table [Schedule] (h : P.Fresh A) :
    P.integral w (fun x => ∑ i ∈ range (q.last+1), P.pairLoss q A B w i x) ≤
    P.integral w (fun x => ∑ i ∈ range (q.last+1), P.pairPayment q A B wn i x) := by
  rw [integral_sum _ _ _ (P.loss_bdd q A B w) wn,
    integral_sum _ _ _ (P.payment_bdd q A B wn) wn]
  exact sum_le_sum fun i _ => P.one_origin q A B wn h i

#print axioms local_table
end Reference.Word
end
end Aloha
