import Truncated

/-! If the unresolved probability has a finite sum (finite mean
clearance time), a deterministic horizon costs a vanishing amount.
We work with finite restrictions and allow different partitions at
different horizons. -/
namespace Aloha.Reference
open Finset Poisson Price Filter Topology
noncomputable section

theorem residual {s : ℕ → ℝ} (p : ∀ i, 0 ≤ s i) (d : Antitone s) (h : Summable s) :
    Tendsto (fun n : ℕ => (n:ℝ)*s n) atTop (𝓝 0) := by
  have t : Tendsto (fun n : ℕ => n/2) atTop atTop := by
    refine tendsto_atTop.mpr fun b => (eventually_ge_atTop (2*b)).mono (fun n hn => ?_)
    omega
  have c := h.hasSum.tendsto_sum_nat
  have r := (c.sub (c.comp t)).const_mul 2
  rw [sub_self,mul_zero] at r
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds r
    (fun n => mul_nonneg (Nat.cast_nonneg _) (p n))
  intro n
  have b := sum_le_sum (s:=Ico (n/2) n) (fun k h => d (mem_Ico.mp h).2.le)
  rw [sum_const,nsmul_eq_mul,Nat.card_Ico,sum_Ico_eq_sub s (Nat.div_le_self _ _)] at b
  have q : (n:ℝ) ≤ 2*((n-n/2:ℕ):ℝ) := by exact_mod_cast (show n ≤ 2*(n-n/2) by omega)
  simp only [Function.comp_apply]
  linarith only [b,mul_le_mul_of_nonneg_right q (p n)]

variable [Schedule]

namespace Frontier
variable {A : ℝ} (F : Frontier A actualWeights)

def raw := letI := F.finite; F.tree.raw F.w (Word.empty F.Atom)
def time := letI := F.finite; F.tree.time F.w
def survival := 1-F.mass

theorem survival_nn : 0 ≤ F.survival := by
  let := F.finite
  exact sub_nonneg.mpr (F.tree.p_le F.w actualWeights F.wn)
theorem price_at_horizon {n : ℕ} (d : F.tree.atMost n) :
    F.score ≤ F.raw+n*F.survival := by
  let := F.finite
  exact Tree.score_horizon F.wn d F.legal

variable {T : ℕ → Frontier A actualWeights}
/-- All assumptions are on the approximating trees and termination.
For consistent horizon restrictions the tail of τ is 1−mass. -/
structure Integrable (T : ℕ → Frontier A actualWeights) : Prop where
  horizon : ∀ n, (T n).tree.atMost n
  decreases : Antitone (fun n => (T n).survival)
  finite : Summable (fun n => (T n).survival)

theorem Integrable.exhaust (h : Integrable T) : Exhausts T := by
  have c := h.finite.tendsto_atTop_zero.const_sub 1
  simpa only [Exhausts,survival,sub_sub_cancel,sub_zero] using c

/-- An upper bound for running sums at deterministic horizons implies
an upper bound for the cleared length. The base score need not itself
converge. -/
theorem Integrable.pass (h : Integrable T) {b : ℕ → ℝ} {B : ℝ}
    (l : ∀ n, (T n).raw ≤ b n) (u : Tendsto b atTop (𝓝 B)) : A ≤ B := by
  have r := residual (fun n => (T n).survival_nn) h.decreases h.finite
  have g := u.add r
  rw [add_zero] at g
  exact upper_controls T h.exhaust (fun n => ((T n).price_at_horizon
    (h.horizon n)).trans (add_le_add_left (l n) _)) g

def meanTime (T : ℕ → Frontier A actualWeights) := ∑' n, (T n).survival

/-- A conditional reduction, explicitly exposing the remaining
finite-expectation bound. A vanishing terminal liability is allowed. -/
theorem Integrable.reduce (h : Integrable T)
    (compatible : ∀ n, (T n).time = ∑ k ∈ range n, (T k).survival)
    {loss : ℕ → ℝ} (vanishes : Tendsto loss atTop (𝓝 0))
    (localBound : ∀ n, (T n).raw ≤ M*(T n).time+loss n) :
    40*A ≤ 21*meanTime T := by
  have c := (h.finite.hasSum.tendsto_sum_nat.const_mul M).add vanishes
  rw [add_zero] at c
  simp_rw [compatible] at localBound
  have r := h.pass localBound c
  unfold M at r
  unfold meanTime
  linarith only [r]

#print axioms Integrable.pass
#print axioms Integrable.reduce
end Frontier
end
end Aloha.Reference
