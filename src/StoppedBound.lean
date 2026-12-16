import RepeatStage
import PublicStop
import VerifiedSchedule

/-! No clearance assumption. If the expected reward were positive
for some block, iteration would accumulate arbitrarily large gains
per final bin while leaving at most one block's mean input per bin.
This contradicts the cleanup bound. -/
namespace Aloha.Access
open Finset Poisson
open scoped Classical
noncomputable section

variable {K L X : Type}

namespace Block
variable {P : Block}

theorem amplify (p : 0 < P.gain) (k : ℕ) :
    ∃ (m : ℕ) (B : Block), 0 < m ∧ B.residual ≤ m * P.mass ∧
      m * (k * (P.gain/2)) ≤ B.gain := by
  induction k with
  | zero =>
    refine ⟨1,P,by decide,?_,by simpa using p.le⟩
    simpa [residual] using P.successes_nn
  | succ k ih =>
    obtain ⟨m,B,mp,r,g⟩ := ih
    obtain ⟨n,C,np,t,u⟩ := advance p mp r
    refine ⟨n*m,C,Nat.mul_pos np mp,t,?_⟩
    push_cast at u ⊢
    linarith only [u,mul_le_mul_of_nonneg_left g (Nat.cast_nonneg (α := ℝ) n)]

theorem no_gain [Schedule] (P : Block) : P.gain ≤ 0 := by
  by_contra! p
  obtain ⟨k,l⟩ := exists_nat_gt ((21 + 44*P.mass) / (P.gain/2))
  have large := (div_lt_iff₀ (by positivity : 0 < P.gain/2)).mp l
  obtain ⟨m,B,mp,r,g⟩ := amplify p k
  have pos : (1:ℝ) ≤ m := by exact_mod_cast mp
  have z := mul_lt_mul_of_pos_left large (by positivity : 0 < (m:ℝ))
  linarith only [z,pos,g,r,B.rough]

end Block

theorem Script.stopped [Schedule] [Fintype K] (s : Script K) {w : K → ℝ} (wn : 0 ≤ w) :
    40 * avg w s.delivered ≤ 21 * avg w s.time := by
  let B : Block := ⟨K,inferInstance,w,wn,s⟩
  exact sub_nonpos.mp (B.gain_eq ▸ B.no_gain : 40 * B.successes - 21 * B.duration ≤ 0)

#print axioms Script.stopped
end
end Aloha.Access

namespace Aloha.Reference
open MeasureTheory Access Poisson Finset
open scoped ENNReal Classical
noncomputable section

variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω]

namespace Stopped
variable (p : Stopped X) (μ : Measure X) [IsFiniteMeasure μ]

theorem finite_by_schedule [Schedule] (n : ℕ) :
    40 * p.successes μ n ≤ 21 * p.elapsed μ n := by
  rw [(p.means μ n).1,(p.means μ n).2]
  exact (p.finiteCut (words [] n) n []).stopped (p.plan.mask _ |>.nn μ)

/-- The expected number of deliveries by min(T,n) is at most
21/40 times its expected duration for every public stopping rule.
The independent marks may already be included in X. -/
theorem finite_bound (n : ℕ) : 40 * p.successes μ n ≤ 21 * p.elapsed μ n := by
  let _ := Certificate.schedule
  exact p.finite_by_schedule μ n

#print axioms finite_bound
end Stopped
end
end Aloha.Reference
