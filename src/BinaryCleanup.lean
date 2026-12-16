import HalfCounts

/-! Finite binary cleanup. For every desired cut h a finite mark
alphabet suffices. Every path shorter than h covers the entire
alphabet. No estimate on the worst-case depth is needed. -/
namespace Aloha.Access
open Finset Poisson
open scoped Classical
noncomputable section

variable {K L X : Type}

namespace Script
variable (s : Script K)

def children := (s.pull (bin false)).seq (s.pull (bin true))

def splitRoot : Script (Bool × K) := .ask Set.univ .stop .stop s.children

theorem child_time (x : Multiset (Bool × K)) :
    s.children.time x =
      s.time (x.filterMap (bin false)) + s.time (x.filterMap (bin true)) := by
  rw [children,time_seq,time_pull,time_pull,s.outside _ _ _ (separate (by decide))]

theorem root_time (x : Multiset (Bool × K)) :
    s.splitRoot.time x = if 2 ≤ x.card then
      1 + (s.time (x.filterMap (bin false)) + s.time (x.filterMap (bin true))) else 1 := by
  rw [← s.child_time]
  simp only [time,splitRoot,run,take_all]
  split_ifs <;> first | omega | simp [Outcome.thenRun]

theorem root_clears {h : ℕ} (p : ∀ x, (s.run x).slots < h → (s.run x).keep = ∅)
    (x : Multiset (Bool × K)) (v : (s.splitRoot.run x).slots < h+1) :
    (s.splitRoot.run x).keep = ∅ := by
  simp only [splitRoot,run,take_all] at *
  split_ifs at v ⊢
  · simp [Outcome.thenRun]
  · simp [Outcome.thenRun]
  simp only [children,run_seq,Outcome.thenRun,run_pull,Outcome.pull,Set.univ_inter] at v ⊢
  have a : ∀ l r : Multiset K, 1 + ((s.run l).slots + (s.run r).slots) < h+1 →
      liftKeep (bin false) (s.run l).keep ∩ liftKeep (bin true) (s.run r).keep = ∅ := by
    intro l r e
    rw [p l (by omega),p r (by omega)]
    ext ⟨i,k⟩
    cases i <;> simp [liftKeep,bin]
  exact a _ _ v

variable [Fintype K] {q : K → ℝ}

theorem root_budget (qt : size q = 1) (qn : 0 ≤ q)
    (p : ∀ m, draw q m s.time ≤ budget m) (n : ℕ) :
    draw (marked fair q) n s.splitRoot.time ≤ budget n := by
  have wt := marked_mass fair qt |>.trans fair_one
  have wn := marked_nn fair_nn qn
  by_cases u : 2 ≤ n
  · have g (i : Bool) :
        draw (marked fair q) n (fun x => s.time (x.filterMap (bin i))) ≤ 2*n - 2 := by
      rw [draw_bin fair qt]
      exact (draw_mono fair_nn (fun x _ => p _)).trans (split_budget i n u)
    have e : draw (marked fair q) n s.splitRoot.time =
        draw (marked fair q) n (fun x => 1 +
          (s.time (x.filterMap (bin false)) + s.time (x.filterMap (bin true)))) :=
      draw_congr wn (fun x m => by rw [root_time,if_pos (m.symm ▸ u)])
    rw [e,draw_add,draw_const wt,draw_add,budget,if_neg (by omega : n ≠ 0)]
    linarith only [g false,g true]
  have e : draw (marked fair q) n s.splitRoot.time = draw (marked fair q) n (fun _ => 1) :=
    draw_congr wn (fun x m => by rw [root_time,if_neg (by omega)])
  rw [e,draw_const wt]
  rcases (by omega : n = 0 ∨ n = 1) with rfl|rfl <;> norm_num [budget]

end Script

theorem cleanup (h : ℕ) :
    ∃ (L : Type) (_ : Fintype L) (q : L → ℝ) (s : Script L), 0 ≤ q ∧ size q = 1 ∧
      (∀ m, draw q m s.time ≤ budget m) ∧ (∀ x, (s.run x).slots < h → (s.run x).keep = ∅) := by
  induction h with
  | zero =>
    have u : size (fun _ : Unit => (1:ℝ)) = 1 := by simp [size]
    refine ⟨Unit,inferInstance,fun _ => 1,.stop,fun _ => zero_le_one,u,?_,by simp⟩
    intro m
    change draw (fun _ : Unit => 1) m (fun _ => ((0 : ℕ) : ℝ)) ≤ _
    rw [draw_const u,Nat.cast_zero]
    exact budget_nn _
  | succ h ih =>
    obtain ⟨L,fin,q,s,qn,qt,b,c⟩ := ih
    exact ⟨Bool × L,inferInstance,marked fair q,s.splitRoot,marked_nn fair_nn qn,
      (marked_mass fair qt).trans fair_one,s.root_budget qt qn b,s.root_clears c⟩

#print axioms cleanup
end
end Aloha.Access
