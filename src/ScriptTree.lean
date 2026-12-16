import AccessScript
import FinitePolicy

/-! A capped script as a legal tree for the information inequality.
We only credit leaves that certify coverage. Null successes are
pruned, and a cap reached exactly at a leaf need not be credited. -/
namespace Aloha.Access
open Finset Poisson
open scoped Classical
noncomputable section

variable {K L X : Type}

open Reference

def probe (A : Finset K) (S : Set K) := A.filter (· ∈ S)

theorem probe_count (A : Finset K) (S : Set K) (x : Multiset K) :
    (takeSet S (takeSet ↑A x)).card = Poisson.count (probe A S) x := by
  rw [take_take,Poisson.count]
  apply congrArg Multiset.card
  exact filter_agree fun _ => by simp [probe]

theorem probe_rest (A : Finset K) (S : Set K) :
    ((↑(A \ probe A S)) : Set K) = ↑A ∩ Sᶜ := by
  ext; simp [probe]; tauto

namespace Script
variable [Fintype K] (w : K → ℝ)

def tree : ℕ → Finset K → Script K → Reference.Tree K
  | 0, _, _ => .omitLeaf
  | _+1, A, .stop => if A = ∅ then .done else .omitLeaf
  | n+1, A, .ask S l m r =>
    let B := probe A S
    .ask B (tree n (A \ B) l)
      (if size (part w B) = 0 then .omitLeaf else tree n (A \ B) m) (tree n A r)

theorem capped (s : Script K) (n : ℕ) (A : Finset K) : (s.tree w n A).atMost n := by
  induction n generalizing A s with
  | zero => rw [tree]; trivial
  | succ n ih =>
    cases s with
    | stop => rw [tree]; split <;> trivial
    | ask S l m r =>
      rw [tree]
      refine ⟨ih _ _,?_,ih _ _⟩
      split
      · trivial
      exact ih _ _

theorem legal [Schedule] (wn : 0 ≤ w) (s : Script K) (n : ℕ) (A : Finset K)
    {I J : Type} {P : Word K J I} (p : P.Remainder w A) :
    (s.tree w n A).legal w actualWeights P := by
  induction n generalizing A s I J with
  | zero => rw [tree]; trivial
  | succ n ih =>
    cases s with
    | stop =>
      rw [tree]
      split
      · apply p.over wn; subst A; simp [part_size]
      trivial
    | ask S l m r =>
      rw [tree,Tree.legal]
      refine ⟨p.fresh (filter_subset _ _),ih _ _ (p.quiet _ _),?_,ih _ _ ⟨p.1,p.2⟩⟩
      split
      · trivial
      rename_i e
      exact ih _ _ (p.success (lt_of_le_of_ne (size_nn (part_nn wn _)) (Ne.symm e)) _)

theorem null_count {B : Finset K} (wn : 0 ≤ w) (z : size (part w B) = 0)
    {x : Multiset K} (l : lives w x) : Poisson.count B x = 0 := by
  rw [Poisson.count,Multiset.card_eq_zero,Multiset.filter_eq_nil]
  exact fun k hk e => l k hk (nil_size wn z e)

def accurate (A : Set K) (n : ℕ) (o : Outcome K) (c d : ℝ) :=
  c ≤ o.slots ∧ 0 ≤ d ∧ (o.slots < n → A ∩ o.keep = ∅ → d = 1)

omit [Fintype K] in
theorem accurate_next {A B : Set K} {n i : ℕ} {o : Outcome K} {c d : ℝ}
    (h : accurate (A ∩ B) n o c d) :
    accurate A (n+1) (Outcome.thenRun ⟨1,i,B⟩ o) (1+c) (0+d) := by
  simp only [accurate, Outcome.thenRun,Nat.cast_add,Nat.cast_one,zero_add,← Set.inter_assoc]
  exact ⟨add_le_add_right h.1 _,h.2.1,fun v => h.2.2 (by omega)⟩

theorem evaluate (wn : 0 ≤ w) {x : Multiset K} (u : lives w x)
    (s : Script K) (n : ℕ) (A : Finset K) :
    accurate ↑A n (s.run (takeSet ↑A x)) ((s.tree w n A).cost x)
      ((s.tree w n A).finished x) := by
  unfold Tree.cost Tree.finished
  induction n generalizing s A with
  | zero => simp [tree,Tree.evalPath,accurate]
  | succ n ih =>
    cases s with
    | stop =>
      rw [tree]
      split
      · simp [run,Tree.evalPath,accurate]
      rename_i e
      simp [run,Tree.evalPath,accurate,e]
    | ask S l m r =>
      simp only [tree,run,Tree.evalPath,byCount,probe_count]
      have g (t : Script K) := ih t (A \ probe A S)
      simp only [probe_rest,← take_take] at g
      split
      · exact accurate_next (g l)
      split
      · rename_i h
        have a : size (part w (probe A S)) ≠ 0 := fun z => by
          have b := null_count w wn z u; omega
        rw [if_neg a]
        exact accurate_next (g m)
      apply accurate_next
      rw [Set.inter_univ]
      exact ih _ _

#print axioms evaluate
end Script
end
end Aloha.Access
