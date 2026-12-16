import StoppedBound
import SeedPolicy

/-! Measurability in an independent public seed and monotonicity of
the two stopped counts. In particular the extended expectations are
not computed by a possibly divergent real sum. -/
namespace Aloha.Reference
open MeasureTheory Access Poisson Finset
open scoped ENNReal Classical
noncomputable section

variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω]

namespace Stopped
variable (p : Stopped X) (μ : Measure X) [IsFiniteMeasure μ]

theorem at_partition {I : Finset History} {n : ℕ} (a : words [] n ⊆ I) :
    let w := (p.plan.mask I).w μ
    let s := p.finiteCut I n []
    p.elapsed μ n = avg w s.time ∧ p.successes μ n = avg w s.delivered := by
  rw [elapsed,successes,p.factor _ _ a]
  have et (x : Multiset X) := Script.time_read (p.finiteCut I n []) x (p.plan.mask I).tag
  have ed (x : Multiset X) := Script.delivered_read (p.finiteCut I n []) x (p.plan.mask I).tag
  rw [funext et,funext ed]
  exact ⟨Poisson.Partition.expectation _ _ _,Poisson.Partition.expectation _ _ _⟩

theorem finite_step (I : Finset History) (n : ℕ) (h : History) (x : Multiset (I → Bool)) :
    ((p.finiteCut I n h).run x).slots ≤ ((p.finiteCut I (n+1) h).run x).slots ∧
    ((p.finiteCut I n h).run x).wins ≤ ((p.finiteCut I (n+1) h).run x).wins := by
  induction n generalizing h x with
  | zero =>
    rw [finiteCut,Script.run]
    exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | succ n ih =>
    rw [finiteCut,finiteCut]
    split
    · exact ⟨le_rfl,le_rfl⟩
    simp only [Script.run]
    split_ifs <;> simp only [Outcome.thenRun,Nat.add_le_add_iff_left] <;> exact ih _ _

theorem mono : Monotone (p.elapsed μ) ∧ Monotone (p.successes μ) := by
  have g (n : ℕ) : p.elapsed μ n ≤ p.elapsed μ (n+1) ∧
      p.successes μ n ≤ p.successes μ (n+1) := by
    let I := words [] (n+1)
    have a := p.at_partition μ (Policy.nested (Nat.le_succ n) [])
    have b := p.at_partition μ (Finset.Subset.refl I)
    rw [a.1,a.2,b.1,b.2]
    have wn := (p.plan.mask I).nn μ
    exact ⟨avg_mono wn (Script.time_bdd _) (Script.time_bdd _) fun x =>
      Nat.cast_le.mpr (p.finite_step I n [] x).1,
      avg_mono wn (Script.wins_bdd _) (Script.wins_bdd _) fun x =>
      Nat.cast_le.mpr (p.finite_step I n [] x).2⟩
  exact ⟨monotone_nat_of_le_succ (fun i => (g i).1),monotone_nat_of_le_succ (fun i => (g i).2)⟩

theorem bounds (n : ℕ) :
    0 ≤ p.successes μ n ∧ p.successes μ n ≤ p.elapsed μ n ∧ p.elapsed μ n ≤ n := by
  let I := words [] n
  let s := p.finiteCut I n []
  have wn := (p.plan.mask I).nn μ
  have a := p.at_partition μ (Finset.Subset.refl I)
  rw [a.1,a.2]
  refine ⟨avg_nn wn s.wins_nn,avg_mono wn s.wins_bdd s.time_bdd s.wins_le,?_⟩
  have e : s.depth ≤ n := by
    have d (k : ℕ) (h : History) : (p.finiteCut I k h).depth ≤ k := by
      induction k generalizing h with
      | zero => rfl
      | succ k ih =>
        rw [finiteCut]
        split
        · exact Nat.zero_le _
        simp only [Script.depth,Nat.add_le_add_iff_right,max_le_iff]
        exact ⟨⟨ih _,ih _⟩,ih _⟩
    exact d n []
  exact (avg_mono wn s.time_bdd (bdd_const n) (fun x =>
    (s.time_le x).trans (Nat.cast_le.mpr e))).trans_eq (avg_const _ _)

structure Joint (plan : Ω → Stopped X) : Prop where
  query : JointQueries (fun ω => (plan ω).plan)
  stop : ∀ h, MeasurableSet {ω | (plan ω).halt h}

namespace Joint
variable {plan : Ω → Stopped X} (m : Joint plan)
include m

/-- At fixed labels only public decisions can depend on the seed. -/
theorem projection (I : Finset History) (n : ℕ) (h : History) (x : Multiset (I → Bool)) :
    Measurable (fun ω => ((plan ω).finiteCut I n h).time x) ∧
      Measurable (fun ω => ((plan ω).finiteCut I n h).delivered x) := by
  induction n generalizing h x with
  | zero => simp only [finiteCut]; exact ⟨measurable_const,measurable_const⟩
  | succ n ih =>
    simp only [finiteCut,apply_ite (fun s : Script (I → Bool) => s.time x),
      apply_ite (fun s : Script (I → Bool) => s.delivered x)]
    constructor
    · apply Measurable.ite (m.stop h) measurable_const
      simp only [Script.time,Script.run]
      split_ifs <;> simp only [Outcome.thenRun,Nat.cast_add] <;>
        exact measurable_const.add (ih _ _).1
    · apply Measurable.ite (m.stop h) measurable_const
      simp only [Script.delivered,Script.run]
      split_ifs <;> simp only [Outcome.thenRun,Nat.cast_add] <;>
        exact measurable_const.add (ih _ _).2

theorem counts (n : ℕ) :
    Measurable (fun ω => (plan ω).elapsed μ n) ∧ Measurable (fun ω => (plan ω).successes μ n) := by
  have w := m.query.weight μ n
  have a (ω : Ω) := (plan ω).means μ n
  simp only [fun ω => (a ω).1,fun ω => (a ω).2]
  have g := (Program.size_measurable w).neg.exp
  exact ⟨g.mul (Program.series_measurable w (fun x => (m.projection _ _ _ x).1)),
    g.mul (Program.series_measurable w (fun x => (m.projection _ _ _ x).2))⟩

#print axioms counts
end Joint
end Stopped
end
end Aloha.Reference
