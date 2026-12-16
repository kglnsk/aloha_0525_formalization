import Protocol

/-! Compile a finite policy. In the version used for the information
inequality, an impossible delivery from a null query is pruned. -/
namespace Aloha.Reference
open Finset Poisson
open scoped Classical
noncomputable section

variable {K J I : Type} [Fintype K] {w : K → ℝ} {S A : Finset K}

theorem nil_size (wn : 0 ≤ w) (a : size (part w S) = 0) {k : K} (h : k ∈ S) :
    w k = 0 := by
  rw [part_size] at a
  exact (sum_eq_zero_iff_of_nonneg (fun j _ => wn j)).mp a k h

namespace Word

def Remainder (P : Word K J I) (w : K → ℝ) (A : Finset K) :=
  (∀ k, k ∈ A ↔ k ∉ P.idle ∧ ∀ j, k ∉ P.success j) ∧
    ∀ j, 0 < size (part w (P.success j))

variable {P : Word K J I}
theorem initial_rem (w : K → ℝ) : (empty K).Remainder w univ := by
  simp [Remainder,empty]

theorem Remainder.over (r : P.Remainder w A) (wn : 0 ≤ w) (q : size (part w A) = 0) :
    P.Over w := by
  refine ⟨fun k hk => ?_,r.2⟩
  by_contra! h
  exact hk (nil_size wn q ((r.1 k).mpr h))

theorem Remainder.fresh (r : P.Remainder w A) (s : S ⊆ A) : P.Fresh S :=
  ⟨disjoint_left.mpr fun k a => ((r.1 k).mp (s a)).1,
    fun j => disjoint_left.mpr fun k a => ((r.1 k).mp (s a)).2 j⟩

theorem Remainder.quiet (r : P.Remainder w A) (S : Finset K) (l : ℝ) :
    (P.quiet S l).Remainder w (A \ S) := by
  refine ⟨fun k => ?_,r.2⟩
  rw [mem_sdiff,r.1]
  simp only [Word.quiet,mem_union,not_or]
  tauto

theorem Remainder.success (r : P.Remainder w A) (s : 0 < size (part w S)) (l : ℝ) :
    (P.deliver S l).Remainder w (A \ S) := by
  constructor
  · intro k
    rw [mem_sdiff,r.1]
    simp only [deliver,Option.forall,Option.elim_none,Option.elim_some]
    tauto
  rintro (_|j)
  · exact s
  exact r.2 j

end Word

namespace Program
variable (w : K → ℝ) (Q : History → Finset K)

def build (trim : Bool) : ℕ → Finset K → History → Tree K
  | 0, A, _ => if size (part w A) = 0 then .done else .omitLeaf
  | n+1, A, h =>
    if size (part w A) = 0 then .done else
      let S := A ∩ Q h
      .ask S (build trim n (A \ S) (.idle::h))
        (if trim ∧ size (part w S) = 0 then .omitLeaf
          else build trim n (A \ S) (.success::h))
        (build trim n A (.collision::h))

theorem depth (t : Bool) (n : ℕ) (A : Finset K) (h : History) :
    (build w Q t n A h).atMost n := by
  induction n generalizing A h with
  | zero => rw [build]; split <;> trivial
  | succ n ih =>
    rw [build]
    split
    · trivial
    refine ⟨ih _ _,?_,ih _ _⟩
    split
    · trivial
    exact ih _ _

theorem legal [Schedule] (wn : 0 ≤ w) (n : ℕ) (A : Finset K) (h : History)
    {P : Word K J I} (r : P.Remainder w A) :
    (build w Q true n A h).legal w actualWeights P := by
  induction n generalizing A h J I with
  | zero =>
    rw [build]
    split
    · exact r.over wn (by assumption)
    trivial
  | succ n ih =>
    rw [build]
    split
    · exact r.over wn (by assumption)
    rw [Tree.legal]
    refine ⟨r.fresh inter_subset_left,ih _ _ (r.quiet _ _),?_,ih _ _ ⟨r.1,r.2⟩⟩
    split
    · trivial
    rename_i e
    exact ih _ _ (r.success (lt_of_le_of_ne (size_nn (part_nn wn _)) (fun v => e ⟨rfl,v.symm⟩)) _)

theorem trimmed (wn : 0 ≤ w) (n : ℕ) (A : Finset K) (h : History)
    {x : Multiset K} (u : lives w x) (c d : ℝ) :
    (build w Q true n A h).evalPath c d x = (build w Q false n A h).evalPath c d x := by
  induction n generalizing A h with
  | zero => simp [build]
  | succ n ih =>
    rw [build,build]
    split
    · rfl
    simp only [Tree.evalPath,ih,Bool.false_eq_true,false_and,if_false,true_and]
    by_cases q : size (part w (A ∩ Q h)) = 0
    · have a : Poisson.count (A ∩ Q h) x = 0 := by
        rw [Poisson.count,Multiset.card_eq_zero,Multiset.filter_eq_nil]
        exact fun k hk e => u k hk (nil_size wn q e)
      simp [byCount,a]
    simp [q,ih]

#print axioms legal
#print axioms trimmed
end Program
end
end Aloha.Reference
