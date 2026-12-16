import CertifiedAccess

/-! The ternary protocol of the original finite clearing proof and
the more general stopped scripts have exactly the same clock when
the stopping test asks for certification. -/
namespace Aloha.Reference
open MeasureTheory Access Poisson Finset
open scoped ENNReal Classical
noncomputable section

variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω]
variable {Y : Type} [MeasurableSpace Y]


namespace Policy
variable (q : Policy X) (μ : Measure X) [IsFiniteMeasure μ]

theorem same_clock (n : ℕ) (h : History) (x : Multiset X) :
    ((q.certify μ).cut n h).time (takeSet (q.uncovered h) x) =
      q.run μ x 1 0 n (q.uncovered h) h := by
  induction n generalizing h with
  | zero => simp [Stopped.cut,Script.time,Script.run,run]
  | succ n ih =>
    have t : μ.real (q.uncovered h) = 0 ↔ (q.certify μ).halt h :=
      measureReal_eq_zero_iff
    have e : q.uncovered h \ (q.uncovered h ∩ q.query h) =
        q.uncovered h ∩ (q.query h)ᶜ := by ext; simp
    have u : (takeSet (q.uncovered h ∩ q.query h) x).card =
        num (q.uncovered h ∩ q.query h) x := rfl
    rw [Stopped.cut,run,if_congr t rfl rfl]
    split
    · simp [Script.time,Script.run]
    simp only [Script.time,Script.run,certify,byCount,take_take,u,e]
    split_ifs <;> simp only [Outcome.thenRun,Nat.cast_add,Nat.cast_one]
    · exact congrArg (1 + ·) (ih (.idle::h))
    · exact congrArg (1 + ·) (ih (.success::h))
    · exact congrArg (1 + ·) (ih (.collision::h))

theorem time_from_tails (n : ℕ) :
    (q.certify μ).elapsed μ n = ∑ k ∈ range n, q.survival μ k := by
  have e : ((q.certify μ).cut n []).time = fun x =>
      ∑ k ∈ range n, q.openAt μ n k (x.map (q.mask (words [] n)).tag) := by
    funext x
    have a := q.same_clock μ n [] x
    rw [uncovered,take_all,count_slots] at a
    rw [a]
    exact sum_congr rfl fun k hk => q.open_all μ (mem_range.mp hk).le x
  rw [Stopped.elapsed,e,(q.mask (words [] n)).expectation μ (fun y =>
    ∑ k ∈ range n, q.openAt μ n k y),
    U_sum (Poisson.Partition.nn _ _) _ (q.openAt μ n) (fun k _ => q.bdd_open μ n k),mul_sum]
  exact sum_congr rfl fun k hk => (q.at_open μ (mem_range.mp hk).le).symm

theorem certify_duration : (q.certify μ).duration μ = q.expectedTime μ := by
  rw [Stopped.duration,expectedTime,ENNReal.tsum_eq_iSup_nat]
  apply iSup_congr; intro n
  rw [q.time_from_tails μ,ENNReal.ofReal_sum_of_nonneg (fun k _ => (q.survival_bounds μ k).1)]

end Policy

theorem certify_mixed (μ : Measure X) [IsFiniteMeasure μ] (ν : Measure Ω)
    (q : Ω → Policy X) (m : JointQueries q) :
    Stopped.expectedDuration μ ν (fun ω => (q ω).certify μ) = mixedTime μ ν q := by
  rw [mixedTime_eq μ ν q (fun n => (m.survival μ n).aemeasurable),Stopped.expectedDuration]
  simp only [Policy.certify_duration]

#print axioms certify_mixed
end
end Aloha.Reference
