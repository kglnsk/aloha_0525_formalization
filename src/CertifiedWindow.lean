import WindowRows
import VerifiedSchedule

/-! Discharge the schedule parameter in the prefix estimate. -/
namespace Aloha.Reference.Word
open Geometry Finset Poisson Price Pricing Scalar
open scoped Classical
noncomputable section

variable {K J I : Type} [Fintype K] (P : Word K J I) (w : K → ℝ) (S : Finset K)

theorem certified_window (wn : 0 ≤ w) (fresh : P.Fresh S)
    {f : Multiset K → ℝ} (bf : Bdd f)
    (q : ∀ y, lives (outside w (· ∈ S)) y → P.Locked y →
      (P.window y).Caps (part w S) (fun x => f (y+x)) (Certificate.witness (size (part w S)))) :
    P.integral w (fun z => f z-P.newPairs w S z) ≤ 0 := by
  let _ := Certificate.schedule
  exact P.by_schedule w S wn fresh bf q

#print axioms certified_window
end
end Aloha.Reference.Word
