import RandomClearing

/-! Recover the stopping time as a first hitting time. The value ⊤
records paths which never certify clearance. This construction is
independent of the analytic estimate and of the choice of prices. -/
namespace Aloha.Reference.Policy
open MeasureTheory Poisson
open scoped Classical ENNReal
noncomputable section

variable {X : Type} [MeasurableSpace X] (plan : Policy X) (μ : Measure X)

/-- Unexamined region after at most n more slots, with the public
history stored in reverse chronological order. -/
def remaining (x : Multiset X) : ℕ → Set X → History → Set X
  | 0, A, _ => A
  | n+1, A, h =>
    if μ.real A = 0 then A else
      let S := A ∩ plan.query h
      if num S x = 0 then remaining x n (A \ S) (.idle::h)
      else if num S x = 1 then remaining x n (A \ S) (.success::h)
      else remaining x n A (.collision::h)

theorem run_cleared (x : Multiset X) (n : ℕ) (A : Set X) (h : History) :
    plan.run μ x 0 1 n A h = 1 ↔ μ.real (plan.remaining μ x n A h) = 0 := by
  induction n generalizing A h with
  | zero => simp [run,remaining]
  | succ n ih =>
    rw [run,remaining]
    simp only [byCount,zero_add]
    split_ifs with a b c
    · simp [a]
    all_goals exact ih _ _

def clearanceTime (x : Multiset X) : WithTop ℕ :=
  if p : ∃ n, μ.real (plan.remaining μ x n Set.univ []) = 0 then
    ((Nat.find p : ℕ) : WithTop ℕ)
  else ⊤

theorem clearanceTime_le (x : Multiset X) (n : ℕ) :
    plan.clearanceTime μ x ≤ (n : WithTop ℕ) ↔
      μ.real (plan.remaining μ x n Set.univ []) = 0 := by
  rw [clearanceTime]
  split
  · rename_i p
    refine (WithTop.coe_le_coe (a := n) (b := Nat.find p)).trans ?_
    refine ⟨fun l => ?_, Nat.find_min' p⟩
    have e : Monotone (fun k => plan.run μ x 0 1 k Set.univ []) :=
      monotone_nat_of_le_succ (fun k => plan.complete μ x k _ _)
    have z := e l
    change plan.run μ x 0 1 (Nat.find p) Set.univ [] ≤
      plan.run μ x 0 1 n Set.univ [] at z
    rw [(plan.run_cleared _ _ _ _ _).mpr (Nat.find_spec p)] at z
    apply (plan.run_cleared _ _ _ _ _).mp
    rcases plan.unit μ x n Set.univ [] with q|q
    · rw [q] at z
      exact False.elim (zero_lt_one.not_ge z)
    exact q
  rename_i p
  exact iff_of_false (WithTop.coe_lt_top n).not_ge (fun e => p ⟨n,e⟩)

theorem alive_eq (n : ℕ) (x : Multiset X) :
    plan.alive μ n x = if (n : WithTop ℕ) < plan.clearanceTime μ x then 1 else 0 := by
  have g := (plan.clearanceTime_le μ x n).trans (plan.run_cleared _ _ _ _ _).symm
  simp only [alive,← not_le,g]
  rcases plan.unit μ x n Set.univ [] with h|h <;> simp [h]

theorem survival_eq (n : ℕ) :
    plan.survival μ n = Poisson.expect μ
      (fun x => if (n : WithTop ℕ) < plan.clearanceTime μ x then 1 else 0) := by
  exact congrArg (Poisson.expect μ) (funext (plan.alive_eq μ n))

#print axioms survival_eq
end
end Aloha.Reference.Policy
