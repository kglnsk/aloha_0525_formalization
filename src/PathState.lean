import PrefixAssets

/-! A signed state at the entrance to a subtree. Each historic term
is evaluated at the record that was available at that slot. -/
namespace Aloha.Tape
open Geometry Finset Poisson Time Price Pricing
open scoped Classical
noncomputable section

variable {K J I : Type} [Fintype K] {D : Tape K} {t : ℕ} {w : K → ℝ}
  {W : Reference.Word K J I} {x z : Multiset K} {d e k l : K}

variable [Schedule] {wn : 0 ≤ w}
variable {P : Type} [Fintype P]
variable {S : Finset K} {b : Prop} {loc : P → K}

def netAmount (D : Tape K) (s : ℕ) (wn : 0 ≤ w) (loc : P → K) :=
  (D.view s wn loc).received - (D.view s wn loc).balance

def state (D : Tape K) (t : ℕ) (wn : 0 ≤ w) (loc : P → K) :=
  D.assets t w (cloud univ loc) + ∑ s ∈ range t, D.netAmount s wn loc

@[simp] theorem state_zero (D : Tape K) (wn : 0 ≤ w) (loc : P → K) :
    D.state 0 wn loc = 0 := by simp [state]

theorem state_step (D : Tape K) (t : ℕ) (S : Finset K) (b : Prop)
    (wn : 0 ≤ w) (loc : P → K) :
    (D.record t S b).state (t+1) wn loc =
      D.state t wn loc + ((D.record t S b).assets (t+1) w (cloud univ loc) -
        D.assets t w (cloud univ loc)) +
      (((D.record t S False).chosen t wn loc).received -
        ((D.record t S False).chosen t wn loc).balance) := by
  have a : (∑ s ∈ range t, (D.record t S b).netAmount s wn loc) =
      ∑ s ∈ range t, D.netAmount s wn loc := by
    refine sum_congr rfl fun s l => ?_
    unfold netAmount view
    rw [← (D.record_agrees t S b).clip_eq (mem_range.mp l)]
  rw [state,state,sum_range_succ,a]
  unfold netAmount view
  rw [current_clip]
  ring

theorem state_le (p : D.Prefix t W) (m : D.Matches t (cloud univ loc)) (wn : 0 ≤ w) :
    D.state t wn loc ≤ D.assets t w (cloud univ loc) -
      ∑ s ∈ range t, partnerCharge (D.history loc) s := by
  have leg := m.legal p.represents.clean p.stop
  have g : (∑ s ∈ range t, (D.view s wn loc).received) ≤
      ∑ s ∈ range t, fundedCost (D.history loc) (D.lengths w) s :=
    Frame.path_funding leg (fun s => D.view s wn loc)
      (fun s _ => D.clip_stop s) (fun s _ => D.clip_through s loc) (D.lengths w)
  simp only [state,netAmount,view_balance,sum_sub_distrib,sum_add_distrib]
  linarith only [g]

#print axioms state_step
#print axioms state_le

end
end Aloha.Tape
