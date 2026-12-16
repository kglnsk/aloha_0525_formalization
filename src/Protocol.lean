import PositionLaw
import PathEval

/-! A deterministic ternary protocol queries an arbitrary measurable
set, intersected with the unexamined region, at every public word.
Histories are stored newest response first. -/
namespace Aloha.Reference
open MeasureTheory Finset Poisson Real
open scoped Classical
noncomputable section

inductive Reply where
  | idle
  | success
  | collision
  deriving DecidableEq
abbrev History := List Reply

def words (h : History) : ℕ → Finset History
  | 0 => ∅
  | n+1 => insert h (words (.idle::h) n ∪ words (.success::h) n ∪ words (.collision::h) n)

structure Policy (X : Type) [MeasurableSpace X] where
  query : History → Set X
  measurable : ∀ h, MeasurableSet (query h)

namespace Policy
variable {X K : Type} [MeasurableSpace X] (plan : Policy X) (μ : Measure X)

def num (S : Set X) (x : Multiset X) := (x.filter (· ∈ S)).card

/-- At the end of n slots, pay d for clearance. Pay c for each slot
that was actually used. This runs on the original positions. -/
def run (x : Multiset X) (c d : ℝ) : ℕ → Set X → History → ℝ
  | 0, A, _ => if μ.real A = 0 then d else 0
  | n+1, A, h =>
    if μ.real A = 0 then d else
      let S := A ∩ plan.query h
      c + byCount (run x c d n (A \ S) (.idle::h))
        (run x c d n (A \ S) (.success::h)) (run x c d n A (.collision::h)) (num S x)

def alive (n : ℕ) (x : Multiset X) := 1-plan.run μ x 0 1 n Set.univ []
def survival (n : ℕ) := Poisson.expect μ (plan.alive μ n)
def mean := ∑' n, plan.survival μ n

theorem unit (x : Multiset X) (n : ℕ) (A : Set X) (h : History) :
    plan.run μ x 0 1 n A h = 0 ∨ plan.run μ x 0 1 n A h = 1 := by
  induction n generalizing A h with
  | zero => rw [run]; split <;> simp
  | succ n ih =>
    rw [run]
    split
    · exact Or.inr rfl
    simp only [zero_add,byCount]
    split_ifs <;> exact ih _ _

theorem complete (x : Multiset X) (n : ℕ) (A : Set X) (h : History) :
    plan.run μ x 0 1 n A h ≤ plan.run μ x 0 1 (n+1) A h := by
  induction n generalizing A h with
  | zero =>
    rw [run]
    split
    · rename_i v; rw [run,if_pos v]
    rcases plan.unit μ x 1 A h with e|e <;> norm_num [e]
  | succ n ih =>
    rw [run,run]
    simp only [zero_add,byCount]
    split_ifs <;> first | exact le_rfl | exact ih _ _

theorem count_slots (x : Multiset X) (n : ℕ) (A : Set X) (h : History) :
    plan.run μ x 1 0 n A h = ∑ k ∈ range n, (1-plan.run μ x 0 1 k A h) := by
  induction n generalizing A h with
  | zero => simp [run]
  | succ n ih =>
    rw [run,sum_range_succ']
    simp only [run,byCount,zero_add]
    split_ifs with a b e
    · simp
    · rw [ih]; ring
    · rw [ih]; ring
    · rw [ih]; ring

/-- The membership vectors of the queries used by a finite horizon
suffice, without assumptions on intersections or the number of packets. -/
def mask (s : Finset History) : Poisson.Partition X (s → Bool) where
  tag := fun x h => decide (x ∈ plan.query h)
  fiber := by
    intro k
    have e : {x | (fun h : s => decide (x ∈ plan.query h)) = k} =
        ⋂ h : s, {x | decide (x ∈ plan.query h) = k h} := by
      ext x
      simp [funext_iff]
    rw [e]
    apply MeasurableSet.iInter
    intro h
    cases t : k h with
    | false =>
      convert (plan.measurable h).compl using 1
      ext x
      simp
    | true =>
      convert plan.measurable h using 1
      ext x
      simp

def bit (s : Finset History) (h : History) : Finset (s → Bool) :=
  if p : h ∈ s then univ.filter (fun k => k ⟨h,p⟩ = true) else ∅

theorem mask_eq {s : Finset History} {h : History} (p : h ∈ s) :
    (plan.mask s).region (bit s h) = plan.query h := by
  ext x
  simp [Poisson.Partition.region,mask,bit,p]

end Policy
end
end Aloha.Reference
