import WindowRows
import ExchangeFunding

/-! A chronological prefix. The collision predicate separates slots
which impose a lower bound from those which clear the query. A dummy
constraint at the upper endpoint keeps the log meaningful even before
the first request. No collision indices are renumbered. -/
namespace Aloha
open Geometry Finset Poisson Time
open scoped Classical
noncomputable section

structure Tape (K : Type) where
  ask : ℕ → Finset K
  busy : ℕ → Prop

namespace Tape
variable {K P : Type} (D : Tape K) {i j t : ℕ} {x y : Multiset K}

def Clean (t : ℕ) := ∀ ⦃i j⦄, i < j → j < t → ¬D.busy i → Disjoint (D.ask i) (D.ask j)

def Matches (t : ℕ) (x : Multiset K) :=
  ∀ i, i < t → (D.busy i ↔ 2 ≤ Poisson.count (D.ask i) x)

def Seen (t : ℕ) (i : ℕ) := i < t ∧ D.busy i

def journal (t : ℕ) (y : Multiset K) : Log K where
  last := t
  old := fun i => if D.Seen t i then D.ask i else ∅
  known := fun i => if D.Seen t i then Poisson.count (D.ask i) y else 2

def history (loc : P → K) : Time.History P := fun i p => loc p ∈ D.ask i
def pending (t : ℕ) (k : K) := ∀ i, i < t → ¬D.busy i → k ∉ D.ask i

theorem journal_count (t : ℕ) (y x : Multiset K) (j : ℕ) :
    (D.journal t y).background x j =
      if D.Seen t j then Poisson.count (D.ask j) (y+x) else 2 := by
  by_cases q : D.Seen t j
  · simp [Log.background,journal,q,count_add]
  simp [Log.background,journal,q,Poisson.count]

theorem journal_mem (t : ℕ) (y : Multiset K) (j : ℕ) (k : K) :
    k ∈ (D.journal t y).old j ↔ D.Seen t j ∧ k ∈ D.ask j := by
  by_cases q : D.Seen t j <;> simp [journal,q]

theorem journal_holds (t : ℕ) (y x : Multiset K) :
    (D.journal t y).holds x ↔ ∀ i, D.Seen t i → 2 ≤ Poisson.count (D.ask i) (y+x) := by
  constructor
  · intro p i h
    simpa only [D.journal_count,if_pos h] using p i h.1.le
  intro q i _
  rw [journal_count]
  split
  · apply q
    assumption
  exact le_rfl

variable {D}
theorem Matches.holds (m : D.Matches t (y+x)) : (D.journal t y).holds x :=
  (D.journal_holds _ _ _).mpr fun i h => (m i h.1).mp h.2

theorem Matches.mono (m : D.Matches t x) (q : j ≤ t) : D.Matches j x :=
  fun i a => m i (lt_of_lt_of_le a q)

theorem Clean.mono (c : D.Clean t) (q : j ≤ t) : D.Clean j :=
  fun _ _ l h => c l (lt_of_lt_of_le h q)

theorem Clean.queried (c : D.Clean t) {k : K} (p : k ∈ D.ask i) (u : i < t) :
    D.pending i k := fun _ h n => fun g => disjoint_left.mp (c h u n) g p

theorem pending.mono {k : K} (p : D.pending t k) (u : j ≤ t) : D.pending j k :=
  fun _ h => p _ (lt_of_lt_of_le h u)

theorem pending.step {k : K} :
    D.pending (t+1) k ↔ D.pending t k ∧ (¬D.busy t → k ∉ D.ask t) := by
  refine ⟨fun p => ⟨p.mono (by omega),p t (by omega)⟩,?_⟩
  rintro ⟨p,q⟩ i u
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ u) with a|rfl
  · exact p i a
  exact q

variable [Fintype K] (D)

def U (t : ℕ) := univ.filter (D.pending t)
theorem memU {k : K} : k ∈ D.U t ↔ D.pending t k := by simp [U]

@[simp] theorem initial : D.U 0 = univ := by ext; simp [memU,pending]

theorem next_busy (p : D.busy t) : D.U (t+1) = D.U t := by
  ext
  simp [memU,pending.step,p]

theorem next_clear (p : ¬ D.busy t) : D.U (t+1) = D.U t \ D.ask t := by
  ext
  simp [memU,pending.step,p]

theorem subset (h : D.Clean (t+1)) : D.ask t ⊆ D.U t :=
  fun _ p => D.memU.mpr (h.queried p (by omega))

#print axioms journal_holds
end Tape
end
end Aloha
