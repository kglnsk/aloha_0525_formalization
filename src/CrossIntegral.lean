import CrossSize

/-! Integrate both deletions with the same unnormalised true-word
weight throughout. The target consists of one two-point term and one
one-point term. -/
namespace Aloha.Tape
open Geometry Finset Poisson Time Price Pricing
open scoped Classical
noncomputable section

variable {K J I : Type} [Fintype K] {D : Tape K} {t : ℕ} {w : K → ℝ}
  {W : Reference.Word K J I} {x z : Multiset K} {d e k l : K} {n : Profile}

theorem Represents.cross_integral (p : D.Represents t W) (c : D.Clean (t+1))
    (wn : 0 ≤ w) (n : Profile) :
    W.integral w (pairs (D.crossSource t w n)) ≤ W.integral w (D.crossBill t w n) := by
  let f := fun k l z => ind W.TrueWord (k ::ₘ l ::ₘ z) * D.crossSource t w n k l z
  let g := fun k l z => ind W.TrueWord (k ::ₘ l ::ₘ z) * D.crossPair t w n k l z
  let h := fun k z => ind W.TrueWord (k ::ₘ z) * D.crossSingle t w n k z
  have bf : ∀ k j, Bdd (f k j) := fun k j =>
    (Bdd.indicator _).mul (D.crossSource_bdd t w n k j)
  have bg : ∀ k j, Bdd (g k j) := fun k j =>
    (Bdd.indicator _).mul (D.crossPair_bdd t w n k j)
  have bh : ∀ k, Bdd (h k) := fun k => (Bdd.indicator _).mul (D.crossSingle_bdd t w n k)
  have z : Bdd (fun x => ∑ k, w k*h k x) := Bdd.sum_fin _ fun k _ => (bdd_const _).mul (bh k)
  unfold crossBill
  rw [W.integral_plus w wn (D.pair_total_bdd t w n) (D.single_total_bdd t wn n)]
  simp only [Reference.Word.integral,pair_restore,pick_restore,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  rw [integrated_pairs wn bf,integrated_pairs wn bg,integrated_pick wn bh,
    ← U_plus wn (integral_pair_bdd w bg) z]
  exact U_mono wn (integral_pair_bdd w bf) ((integral_pair_bdd w bg).add z)
    (fun x _ => p.cross_point c wn n x)

#print axioms Represents.cross_integral
end
end Aloha.Tape
