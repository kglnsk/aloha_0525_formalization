import PathStep

/-! No residual is needed on a completed branch. On an unfinished
branch the bound is linear in the number of preceding queries. -/
namespace Aloha.Price
noncomputable section

def tailRate : ℝ := delta + 2 * solo + psi

theorem tailRate_eq : tailRate = 39431 / 100000 := by
  norm_num [tailRate,delta,solo,psi]

theorem tailRate_nn : 0 ≤ tailRate := by rw [tailRate_eq]; norm_num

end
end Aloha.Price

namespace Aloha.Tape
open Geometry Finset Poisson Time Price Pricing
open scoped Classical
noncomputable section

variable {K J I : Type} [Fintype K] {D : Tape K} {t : ℕ} {w : K → ℝ}
  {W : Reference.Word K J I} {x z : Multiset K} {d e k l : K}

variable [Schedule] {wn : 0 ≤ w}
variable {P : Type} [Fintype P]
variable {S : Finset K} {b : Prop} {loc : P → K}

namespace Prefix
variable (p : D.Prefix t W)
include p

theorem complete (wn : 0 ≤ w) (truth : W.TrueWord (cloud univ loc))
    (l : lives w (cloud univ loc)) (r : W.Over w) : D.state t wn loc ≤ 0 := by
  have m := p.represents.sound _ truth
  have g : ∀ a, Delivered (D.history loc) t a := by
    intro a
    by_contra u
    exact p.represents.over_pending r l
      (cloud_mem.mpr ⟨a,mem_univ _,rfl⟩) (m.pending_iff.mpr u)
  have z := state_le p m wn
  rw [p.represents.asset_end r l, partner_closed (m.legal p.represents.clean p.stop) g,
    sub_zero] at z
  exact z

theorem unfinished (wn : 0 ≤ w) (truth : W.TrueWord (cloud univ loc)) (n : ℕ) :
    D.state t wn loc ≤ tailRate * (↑(t+n) : ℝ) := by
  have m := p.represents.sound _ truth
  have g := partner_residual (m.legal p.represents.clean p.stop) t
  refine le_trans (state_le p m wn) (le_trans ?_
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_add_right t n)) tailRate_nn))
  unfold tailRate
  linarith only [g,(D.assets_range t wn (cloud univ loc)).2]

#print axioms complete
#print axioms unfinished
end Prefix

end
end Aloha.Tape
