import ChronologicalOrders

/-! The three position sets at two successive times. The argument x
contains all other original packets, including those delivered earlier.
Pending positions are selected by the intensity measure. -/
namespace Aloha
open Geometry Finset Poisson Time
open scoped Classical
noncomputable section

namespace Geometry.Box
variable {K : Type}

theorem sets {D F : Box K} (s : D.S = F.S) (r : D.R = F.R) (e : D.E = F.E) :
    D = F := by
  cases D
  cases F
  congr

end Geometry.Box
namespace Tape
variable {K : Type} [Fintype K] (D : Tape K) {i j t : ℕ} {k l : K} {x : Multiset K}

def outer (t : ℕ) (x : Multiset K) := (D.prior t x).broad (D.restOf t x)

theorem mem_outer :
    k ∈ D.outer t x ↔ ∀ j, D.Seen t j → Poisson.count (D.ask j) x = 0 → k ∈ D.ask j := by
  simp only [outer,Log.broad,mem_filter,mem_univ,true_and,D.prior_count]
  change (∀ j, j ≤ t → _ → k ∈ (D.journal t _).old j) ↔ _
  simp only [D.journal_mem]
  refine ⟨fun q j h e => (q j h.1.le (by rw [if_pos h,e])).2,?_⟩
  intro q j _ u
  split at u
  · rename_i h
    exact ⟨h,q j h u⟩
  contradiction

theorem mem_R :
    k ∈ (D.rect t i x).R ↔ ∀ j, D.Seen t j →
      (Poisson.count (D.ask j) x = 0 ∨ i < j ∧ Poisson.count (D.ask j) x = 1) → k ∈ D.ask j := by
  simp only [rect,Log.box,Log.full,mem_filter,mem_univ,true_and,Rectangle.InR,Log.bits,
    decide_eq_true_eq,D.prior_count]
  change (∀ j, j ≤ t → _ → k ∈ (D.journal t _).old j) ↔ _
  simp only [D.journal_mem]
  refine ⟨fun q j h e => (q j h.1.le (by rw [if_pos h]; exact e)).2,?_⟩
  intro q j _ u
  by_cases h : D.Seen t j
  · rw [if_pos h] at u
    exact ⟨h,q j h u⟩
  simp [h] at u

theorem mem_S :
    k ∈ (D.rect t i x).S ↔ ∀ j, D.Seen t j → Poisson.count (D.ask j) x ≤ 1 → k ∈ D.ask j := by
  simp only [rect,Log.box,Log.support,mem_filter,mem_univ,true_and,Rectangle.InS,Log.bits,
    decide_eq_true_eq,D.prior_count]
  change (∀ j, j ≤ t → _ → k ∈ (D.journal t _).old j) ↔ _
  simp only [D.journal_mem]
  refine ⟨fun q j h e => (q j h.1.le (by rw [if_pos h]; exact e)).2,?_⟩
  intro q j _ u
  by_cases h : D.Seen t j
  · rw [if_pos h] at u
    exact ⟨h,q j h u⟩
  simp [h] at u

theorem rect_E : (D.rect t i x).E = D.outer t x \ (D.rect t i x).R := rfl

theorem rect_sub : (D.rect t i x).R ⊆ D.outer t x :=
  fun _ a => D.mem_outer.mpr fun j h g => D.mem_R.mp a j h (Or.inl g)

omit [Fintype K] in
theorem seen_succ (t : ℕ) (G : ℕ → Prop) :
    (∀ i, D.Seen (t+1) i → G i) ↔ (∀ i, D.Seen t i → G i) ∧ (D.busy t → G t) := by
  refine ⟨fun h => ⟨fun j v => h j ⟨Nat.lt_succ_of_lt v.1,v.2⟩,
    fun u => h _ ⟨Nat.lt_succ_self _,u⟩⟩,?_⟩
  rintro ⟨q,r⟩ j ⟨l,u⟩
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with g|rfl
  · exact q j ⟨g,u⟩
  exact r u

theorem outer_next :
    k ∈ D.outer (t+1) x ↔ k ∈ D.outer t x ∧
      (D.busy t → Poisson.count (D.ask t) x = 0 → k ∈ D.ask t) := by
  rw [mem_outer,mem_outer,D.seen_succ]

theorem S_next :
    k ∈ (D.rect (t+1) i x).S ↔ k ∈ (D.rect t i x).S ∧
      (D.busy t → Poisson.count (D.ask t) x ≤ 1 → k ∈ D.ask t) := by
  rw [mem_S,mem_S,D.seen_succ]

theorem R_next (h : i < t) :
    k ∈ (D.rect (t+1) i x).R ↔ k ∈ (D.rect t i x).R ∧
      (D.busy t → Poisson.count (D.ask t) x ≤ 1 → k ∈ D.ask t) := by
  rw [mem_R,mem_R,D.seen_succ]
  simp only [h,true_and,show ∀ n : ℕ, (n = 0 ∨ n = 1) ↔ n ≤ 1 by intro; omega]

end Tape
end
end Aloha
