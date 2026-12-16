import Qualification

/-! Flipping the order of the two candidates in any fixed set of cells
is a measure-preserving involution. If a second choice is absent the
list is left unchanged. Both labels then represent the same point. -/
namespace Aloha.Info
open Finset Clock Discrete Bits
open scoped Classical
noncomputable section

variable {J I K : Type} {n : ℕ}

def shift (e y : Labels J) : Labels J := fun j => if e j then !y j else y j
theorem twice (e y : Labels J) : shift e (shift e y) = y := by
  ext j
  cases v : e j <;> simp [shift,v]

abbrev Sample (J K : Type) (n : ℕ) := (J → K) × (J → Trial K n)

def swap (e : Labels J) (z : Sample J K n) : Sample J K n :=
  (fun j => pick (z.1 j) (z.2 j) (e j), fun j =>
    (if e j = true ∧ (z.2 j).2 ≠ none then z.1 j else (z.2 j).1, (z.2 j).2))

theorem swap_twice (e : Labels J) (z : Sample J K n) : swap e (swap e z) = z := by
  apply Prod.ext
  · funext j
    simp only [swap,pick]
    split <;> rfl
  · funext j
    apply Prod.ext
    · simp only [swap,pick]
      split <;> rfl
    · rfl

def exchange (e : Labels J) : Sample J K n ≃ Sample J K n :=
  ⟨swap e,swap e,swap_twice e,swap_twice e⟩

theorem swap_pick (e y : Labels J) (z : Sample J K n) (j : J) :
    pick ((swap e z).1 j) ((swap e z).2 j) (y j) = pick (z.1 j) (z.2 j) (shift e y j) := by
  by_cases q : (z.2 j).2 = none <;> cases a : e j <;> cases b : y j <;> simp [swap,pick,shift,q,a,b]

namespace Cells
variable [Fintype J] [Fintype K] (C : Cells J I K)
def prob (z : Sample J K n) := joint C.loc z.1*C.law n z.2
def labelSet (z : Sample J K n) := feasible (C.tests z.1 z.2)
def locks (z : Sample J K n) (e : Labels J) := forcedSet (C.labelSet z) (C.order z.2) e

theorem prob_nn (z : Sample J K n) : 0 ≤ C.prob z :=
  mul_nonneg (prod_nonneg fun j _ => C.loc_nn j _) (C.law_nn _)

theorem swap_prob (e : Labels J) (z : Sample J K n) : C.prob (swap e z) = C.prob z := by
  unfold prob law joint
  rw [← prod_mul_distrib,← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  simp only [swap,pick,draw]
  split <;> ring

theorem swap_labels (e y : Labels J) (z : Sample J K n) :
    y ∈ C.labelSet (swap e z) ↔ shift e y ∈ C.labelSet z := by
  simp only [labelSet,feasible_iff,Bits.hits,tests,swap_pick]
  rfl

theorem swap_zero (e : Labels J) (z : Sample J K n) :
    (fun _ => false) ∈ C.labelSet (swap e z) ↔ e ∈ C.labelSet z := by
  rw [swap_labels,show shift e (fun _ => false) = e by ext j; cases t : e j <;> simp [shift,t]]

theorem swap_locks (e : Labels J) (z : Sample J K n) :
    C.locks (swap e z) (fun _ => false) = C.locks z e := by
  ext i
  simp only [locks,forcedSet,mem_filter,mem_univ,true_and]
  have ord : C.order (swap e z).2 = C.order z.2 := rfl
  rw [ord]
  constructor
  · intro f y hy k
    have py : shift e y ∈ C.labelSet (swap e z) := by rwa [swap_labels,twice]
    have v := f (shift e y) py (fun j h => by
      simp only [shift,k j h]; cases e j <;> rfl)
    simp only [shift] at v
    cases t : e i <;> simp_all
  · intro f y hy k
    have u := (C.swap_labels e y z).mp hy
    have v := f (shift e y) u (fun j h => by
      simp only [shift,k j h]; cases e j <;> rfl)
    simp only [shift] at v
    cases t : e i <;> simp_all

#print axioms swap_prob
#print axioms swap_locks
end Cells
end
end Aloha.Info
