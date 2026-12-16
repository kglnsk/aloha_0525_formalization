import ScriptTree
import CleanupCut
import FiniteEstimate

/-! From the verified finite estimate to an inequality with a
linear charge for the packets left undelivered by any script. -/
namespace Aloha.Access
open Finset Poisson
open scoped Classical
noncomputable section

variable {K L X : Type}

open Filter Topology Reference Price

variable [Fintype K] {w : K → ℝ} (s : Script K) [Schedule]

def Script.front (wn : 0 ≤ w) (i : ℕ) {A : ℝ} (e : size w = A) :
    Frontier A actualWeights where
  Atom := K
  finite := inferInstance
  w := w
  wn := wn
  size_eq := e
  tree := s.tree w (i+1) univ
  legal := s.legal w wn _ _ (Word.initial_rem _)

theorem Script.front_time (wn : 0 ≤ w) (i : ℕ) {A : ℝ} (e : size w = A) :
    (s.front wn i e).time ≤ avg w s.time := by
  let t := s.tree w (i+1) univ
  change t.time w ≤ _
  rw [Reference.Tree.time_eq wn]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply U_mono wn (t.path_bdd 1 0) s.time_bdd
  intro x l
  have b := (s.evaluate w wn l (i+1) univ).1
  simp only [coe_univ,take_all] at b
  exact b

theorem Script.front_tail (wn : 0 ≤ w) (i : ℕ) {A : ℝ} (e : size w = A) {h : ℕ}
    (hi : i < h) (p : ∀ x, (s.run x).slots < h → (s.run x).keep = ∅) :
    (s.front wn i e).survival ≤ avg w (s.late i) := by
  let t := s.tree w (i+1) univ
  have u : avg w (fun x => 1 - s.late i x) ≤ avg w t.finished := by
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    apply U_mono wn ((bdd_const _).sub (Bdd.indicator _)) t.finished_bdd
    intro x l
    have a := (s.evaluate w wn l (i+1) univ).2
    simp only [coe_univ,take_all,Set.univ_inter] at a
    unfold ind
    split
    · rw [sub_self]; exact a.1
    rename_i v
    rw [sub_zero]
    exact (a.2 (by omega) (p x (by omega))).ge
  rw [avg_sub wn (bdd_const 1) (show Bdd (s.late i) from Bdd.indicator _),avg_const] at u
  change 1 - t.p w actualWeights ≤ _
  rw [Reference.Tree.p_eq wn]
  exact sub_le_comm.mp u

theorem Script.approx (wn : 0 ≤ w) {ε : ℝ} (ep : 0 < ε) :
    ∃ (F : Frontier (size w) actualWeights) (n : ℕ),
      1 ≤ n ∧ F.tree.atMost n ∧ F.time ≤ s.allowanceCost w ∧ n * F.survival ≤ ε := by
  obtain ⟨h,j⟩ := harmonic_budget (s.allowanceCost w) ep
  obtain ⟨L,fin,q,t,qn,qt,b,c⟩ := cleanup h
  have bound := s.cleanup_time wn qn qt t b
  have wm := marked_nn wn qn
  obtain ⟨i,hi,hu⟩ := (s.stage t).small_tail wm j bound
  let e := marked_mass w qt
  refine ⟨(s.stage t).front wm i e, i+1, by omega, (s.stage t).capped _ _ _,
    ((s.stage t).front_time wm _ e).trans bound,?_⟩
  rw [Nat.cast_succ]
  exact (mul_le_mul_of_nonneg_left ((s.stage t).front_tail wm i e hi (s.stage_clears t c))
    (by positivity)).trans hu

theorem Script.rough (wn : 0 ≤ w) : 40 * size w ≤ 21 * s.allowanceCost w := by
  let ε := fun i : ℕ => 1 / ((i:ℝ)+1)
  have ec : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose T n r d t u using fun i => s.approx wn (show 0 < ε i by unfold ε; positivity)
  have tail : Tendsto (fun i => (T i).survival) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ec
      (fun i => (T i).survival_nn)
    exact fun i => (le_mul_of_one_le_left (T i).survival_nn
      (by exact_mod_cast r i : (1:ℝ) ≤ n i)).trans (u i)
  have full : Frontier.Exhausts T := by
    simpa only [Frontier.Exhausts,Frontier.survival,sub_sub_cancel,sub_zero] using tail.const_sub 1
  have c := (ec.const_mul (tailRate + 1)).const_add (M*s.allowanceCost w)
  rw [mul_zero,add_zero] at c
  have z : size w ≤ M*s.allowanceCost w := by
    apply Frontier.upper_controls T full _ c
    intro i
    have a := ((T i).price_at_horizon (d i)).trans
      (add_le_add_left (finite_estimate.frontier (T i) _ (d i)) _)
    have tm := mul_le_mul_of_nonneg_left (t i) (by norm_num [M] : 0 ≤ M)
    have sm := mul_le_mul_of_nonneg_left (u i) tailRate_nn
    linarith only [a,tm,sm,u i]
  unfold M at z
  linarith only [z]

#print axioms Script.rough
end
end Aloha.Access
