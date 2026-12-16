import BinaryCleanup
import Mathlib.Analysis.PSeries

/-! A finite layer-cake argument. Given a common bound on expected
cost, one can cap the cleanup where n Pr(T ≥ n) is as small as
desired. Thus we need neither infinite trees nor a tail assumption. -/
namespace Aloha.Access
open Finset Poisson
open scoped Classical
noncomputable section

variable {K L X : Type}

open Filter

variable [Fintype K] {w : K → ℝ} (s : Script K)

def Script.late (i : ℕ) := ind (fun x => i+1 ≤ (s.run x).slots)

theorem Script.tail_sum (wn : 0 ≤ w) (h : ℕ) :
    ∑ i ∈ range h, avg w (s.late i) ≤ avg w s.time := by
  have b (i : ℕ) (_ : i ∈ range h) : Bdd (s.late i) := Bdd.indicator _
  rw [← avg_sum wn _ _ b]
  apply avg_mono wn (Bdd.sum_fin _ b) s.time_bdd
  intro x
  let A := (range h).filter (fun i => i+1 ≤ (s.run x).slots)
  have sub : A ⊆ range (s.run x).slots :=
    fun _ hi => mem_range.mpr (mem_filter.mp hi).2
  have l := card_le_card sub
  rw [card_range] at l
  have e : (∑ i ∈ range h, s.late i x) = ∑ _ ∈ A, (1:ℝ) := by
    unfold A
    rw [sum_filter]
    refine sum_congr rfl fun i _ => ?_
    unfold late ind
    split_ifs <;> rfl
  rw [e,sum_const,nsmul_eq_mul,mul_one,time]
  exact_mod_cast l

theorem harmonic_budget (C : ℝ) {ε : ℝ} (e : 0 < ε) :
    ∃ h : ℕ, C < ε * ∑ i ∈ range h, (1 / ((i:ℝ) + 1)) := by
  obtain ⟨h,hh⟩ := (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually
    (eventually_gt_atTop (C/ε))).exists
  exact ⟨h,(div_lt_iff₀' e).mp hh⟩

theorem Script.small_tail (wn : 0 ≤ w) {h : ℕ} {ε C : ℝ}
    (j : C < ε * ∑ i ∈ range h, (1 / ((i:ℝ) + 1))) (hc : avg w s.time ≤ C) :
    ∃ i < h, ((i:ℝ)+1) * avg w (s.late i) ≤ ε := by
  by_contra! p
  apply not_le_of_gt j
  rw [mul_sum]
  refine le_trans (sum_le_sum fun i hi => ?_) ((s.tail_sum wn h).trans hc)
  rw [← mul_div_assoc,mul_one]
  exact ((div_lt_iff₀' (by positivity : 0 < (i:ℝ)+1)).mpr (p i (mem_range.mp hi))).le

def Script.allowanceCost (w : K → ℝ) :=
  avg w s.time + 1 + 4*(size w - avg w s.delivered)

theorem Script.cleanup_time [Fintype L] {q : L → ℝ} (wn : 0 ≤ w)
    (qn : 0 ≤ q) (qt : size q = 1) (t : Script L)
    (b : ∀ k, draw q k t.time ≤ budget k) :
    avg (marked w q) (s.stage t).time ≤ s.allowanceCost w := by
  have bf : Bdd (fun x => draw q (s.rest x).card t.time) := by
    obtain ⟨B,h,p⟩ := t.time_bdd
    exact ⟨B,h,fun _ => draw_bound qn qt p _⟩
  have bg := (bdd_const 1).sub ((bdd_const 4).mul s.wins_bdd)
  have u := avg_count wn bf bg 4 (fun x => by
    have e := (b (s.rest x).card).trans (budget_le _)
    linarith only [e,s.balance x])
  rw [avg_sub wn (bdd_const 1) ((bdd_const _).mul s.wins_bdd),avg_const,avg_mul] at u
  rw [time_stage _ _ wn qn qt,allowanceCost]
  linarith only [u]

#print axioms Script.cleanup_time
end
end Aloha.Access
