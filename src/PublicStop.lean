import PullScript
import Clearance

/-! Any stopping rule decided by the public word is allowed. At
horizon n one evaluates the rule at min(T,n), continuing through
empty slots if necessary. No condition on the unexamined set. -/
namespace Aloha.Reference
open MeasureTheory Access Poisson Finset
open scoped ENNReal Classical
noncomputable section

variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω]

/-- The empty history is included. The protocol stops the first
time the predicate holds, or at the imposed horizon. -/
structure Stopped (X : Type) [MeasurableSpace X] where
  plan : Policy X
  halt : History → Prop

namespace Stopped
variable (p : Stopped X) (μ : Measure X)

def cut : ℕ → History → Script X
  | 0, _ => .stop
  | n+1, h => if p.halt h then .stop else .ask (p.plan.query h)
      (cut n (.idle :: h)) (cut n (.success :: h)) (cut n (.collision :: h))

theorem depth_cut (n : ℕ) (h : History) : (p.cut n h).depth ≤ n := by
  induction n generalizing h with
  | zero => simp [cut,Script.depth]
  | succ n ih =>
    rw [cut]
    split
    · simp [Script.depth]
    simp only [Script.depth, Nat.add_le_add_iff_right, max_le_iff]
    exact ⟨⟨ih _,ih _⟩,ih _⟩

def elapsed (n : ℕ) := expect μ (p.cut n []).time
def successes (n : ℕ) := expect μ (p.cut n []).delivered

def finiteCut (I : Finset History) : ℕ → History → Script (I → Bool)
  | 0, _ => .stop
  | n+1, h => if p.halt h then .stop else .ask (↑(Policy.bit I h))
      (finiteCut I n (.idle :: h)) (finiteCut I n (.success :: h))
      (finiteCut I n (.collision :: h))

theorem factor {I : Finset History} (n : ℕ) (h : History) (a : words h n ⊆ I) :
    p.cut n h = (p.finiteCut I n h).read (p.plan.mask I).tag := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    have sub (j : Reply) : words (j::h) n ⊆ I := by
      intro q hq; exact a (by cases j <;> simp [words,hq])
    have b : select (some ∘ (p.plan.mask I).tag) (↑(Policy.bit I h)) =
        p.plan.query h := by
      rw [← p.plan.mask_eq (a (by simp [words] : h ∈ words h (n+1)))]
      ext; simp [select,Poisson.Partition.region]
    rw [cut,finiteCut]
    split
    · rfl
    simp only [Script.read,Script.pull,b,ih _ (sub .idle),ih _ (sub .success),
      ih _ (sub .collision)]

variable [IsFiniteMeasure μ]

theorem means (n : ℕ) :
    let w := p.plan.W μ n
    let s := p.finiteCut (words [] n) n []
    p.elapsed μ n = Real.exp (-size w) * U w s.time ∧
      p.successes μ n = Real.exp (-size w) * U w s.delivered := by
  simp only [elapsed,successes,p.factor n [] (Finset.Subset.refl _)]
  have et (x : Multiset X) := Script.time_read (p.finiteCut (words [] n) n []) x
    (p.plan.mask (words [] n)).tag
  have ed (x : Multiset X) := Script.delivered_read (p.finiteCut (words [] n) n []) x
    (p.plan.mask (words [] n)).tag
  rw [funext et,funext ed]
  exact ⟨Poisson.Partition.expectation _ _ _,Poisson.Partition.expectation _ _ _⟩

#print axioms means
end Stopped
end
end Aloha.Reference
