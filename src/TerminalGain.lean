import ForgetClock
import TagCosts

/-! The positional part of the information bound. There are no
stochastic hypotheses here: x is drawn independently in every success
cell and the clocks and choice bits have been eliminated. -/
namespace Aloha.Info.Cells
open Finset Clock Discrete Bits Real Filter Topology
open scoped Classical
noncomputable section

variable {J I K : Type} [Fintype J] [Fintype K] [Fintype I] (C : Cells J I K)
variable {n : ℕ}

def credited (x : J → K) (n : ℕ) := ∑ j, ∑ i, C.credit x n j i
def earned (x : J → K) := ∑ j, ∑ i, C.q x j i *
  duration (C.speed x j i) (Normal.clock (C.a j))
def change (x : J → K) :=
  (∑ j, Normal.gain (C.a j) (C.a j-C.b x j)) - ∑ i, Normal.payment (C.d i)
def baseMass := pr (joint C.loc) C.Good
def extra := ∑ x with C.Good x, joint C.loc x*C.change x

theorem credit_limit (x : J → K) : Tendsto (C.credited x) atTop (𝓝 (C.earned x)) := by
  unfold earned credited credit
  refine tendsto_finsetSum _ (fun j _ => tendsto_finsetSum _ fun i _ => ?_)
  simpa only [mul_one] using
    ((correction (C.a j) (C.speed x j i)).const_mul (C.q x j i)).mul_const
      (duration (C.speed x j i) (Normal.clock (C.a j)))

theorem avg_row (d : ℝ) (x : J → K) (hn : 0 < n) :
    (if C.Good x then joint C.loc x * (1+d+log 2*C.credited x n) else 0) ≤
      ∑ s : J → Trial K n, C.prob (x,s)*C.amount d (x,s) (fun _ => false) := by
  have e (s : J → Trial K n) : (fun _ => false) ∈ C.labelSet (x,s) ↔ C.Good x :=
    C.feasible_true x s
  simp only [prob,amount,e]
  by_cases g : C.Good x
  · simp only [if_pos g,mul_assoc,← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun j _ => C.loc_nn j _)
    have p := mul_le_mul_of_nonneg_left (lower g hn) bitsPos.le
    simp only [mul_add (C.law n _),sum_add_distrib,← sum_mul,C.law_one hn,one_mul]
    conv_rhs at p => rw [mul_sum]
    apply add_le_add_right
    convert p using 1
    · rfl
    exact sum_congr rfl fun s _ => by unfold locks labelSet; ring
  simp [g]

theorem discrete_bound (d : ℝ) (hn : 0 < n) :
    (∑ x with C.Good x, joint C.loc x*(1+d+log 2*C.credited x n)) ≤
      exp d*C.possibleMass 1 := by
  rw [← C.possible hn]
  apply le_trans _ (C.entropy_bound n d)
  rw [sum_filter,avg,Fintype.sum_prod_type]
  exact sum_le_sum fun x _ => C.avg_row d x hn

theorem continuous_bound (d : ℝ) :
    (∑ x with C.Good x, joint C.loc x*(1+d+log 2*C.earned x)) ≤
      exp d*C.possibleMass 1 := by
  apply le_of_tendsto (f:=fun n => ∑ x with C.Good x, joint C.loc x*(1+d+log 2*C.credited x n))
    (x:=atTop) _ ((eventually_gt_atTop 0).mono fun _ hn => C.discrete_bound d hn)
  exact tendsto_finsetSum _ fun x _ =>
    (((C.credit_limit x).const_mul _).const_add _).const_mul _

theorem terminalGain (d : ℝ) :
    (1+d)*C.baseMass + C.extra ≤ exp d*C.possibleMass 1 := by
  apply le_trans _ (C.continuous_bound d)
  rw [baseMass,pr,extra,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun x hx => ?_
  have g : C.Good x := (mem_filter.mp hx).2
  have u : C.change x ≤ log 2*C.earned x := (C.plan g).total
  have z : 0 ≤ joint C.loc x := prod_nonneg fun j _ => C.loc_nn j _
  linarith only [mul_le_mul_of_nonneg_left u z]

#print axioms terminalGain
end
end Aloha.Info.Cells
