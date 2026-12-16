import WordWindow
import Schedule

/-! A single schedule is used for the scoring weights, the local
inequalities and the integral at every exterior. -/
namespace Aloha.Reference.Word
open Geometry Finset Poisson Price Pricing Scalar
open scoped Classical
noncomputable section

variable {K J I : Type} [Fintype K] (P : Word K J I) (w : K → ℝ) (S : Finset K)
variable [Schedule]

def atWindow (f : Multiset K → ℝ) :=
  ∀ y, lives (outside w (· ∈ S)) y → P.Locked y →
    (P.window y).Caps (part w S) (fun x => f (y+x)) (Schedule.row (size (part w S)))

theorem by_schedule (wn : 0 ≤ w) (fresh : P.Fresh S)
    {f : Multiset K → ℝ} (bf : Bdd f) (q : P.atWindow w S f) :
    P.integral w (fun z => f z-P.newPairs w S z) ≤ 0 :=
  P.window_estimate w S wn fresh (Schedule.tests _) bf q

theorem step_values (y x : Multiset K) (oy : lives (outside w (· ∈ S)) y)
    (ix : lives (part w S) x) :
    let a := size (part w S)
    let b := len (part w S) (P.window y).E
    let r := Schedule.row a
    let h := budget a r
    P.stepScore w S (y+x) - M = byCount (g0 a h r) (singleBase a b h r) (-h) x.card := by
  rw [stepScore,width_eq,(projections oy ix).1,count_add,count_out oy,count_self (part_mem ix),
    zero_add]
  exact scalar_link _ _ _

#print axioms by_schedule
#print axioms step_values
end
end Aloha.Reference.Word
