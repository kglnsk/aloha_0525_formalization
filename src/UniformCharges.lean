import AwayTriple

/-! Bounds independent of the number of labels. At each origin the
third row has at most two ordered terms. The gross withdrawal is a
sum over a subset of the previous times. -/
namespace Aloha.Tape
open Geometry Finset Poisson Time Price Pricing
open scoped Classical
noncomputable section

variable {K J I : Type} [Fintype K] {D : Tape K} {t : ℕ} {w : K → ℝ}
  {W : Reference.Word K J I} {x z : Multiset K} {d e k l : K} {n : Profile}

variable (D t) (wn : 0 ≤ w)

theorem third_bdd (n : Profile) : Bdd (D.third t wn n) := by
  refine bdd_sum (g:=fun i => pairs (D.thirdRow t i wn n)) (range t) ?_
  intro i
  obtain ⟨M,p,h⟩ := finite_bound (fun d : (Σ R : Box K, Band R (D.ask t)) × Bool × Exterior =>
    (d.1.2.data (part_nn wn (D.U t))).third n d.2.1 d.2.2 / 2)
  refine ⟨2*M,by positivity,fun x => pair_bound (D.ask i) p ?_ ?_ x⟩
  · intro k l z
    rw [thirdRow]
    split
    · exact h (⟨D.rect t i z,D.band t i z⟩,D.oneOther t z,D.category t l z)
    rwa [abs_zero]
  intro k l z g
  have a : D.remote t i k l z := by_contra fun a => g (if_neg a)
  exact a.active.two

theorem direct_bdd [Schedule] (c : D.Clean (t+1)) (h : 0 < D.length t w) :
    Bdd (D.direct t wn (Schedule.row (D.length t w))) := by
  have e : D.direct t wn (Schedule.row (D.length t w)) =
      fun z => D.table t wn z - D.third t wn (Schedule.row (D.length t w)) z := by
    funext z
    rw [D.table_rows t wn c h,add_sub_cancel_right]
  rw [e]
  exact (D.table_bdd t wn).sub (D.third_bdd t wn _)

#print axioms direct_bdd

end
end Aloha.Tape


namespace Aloha.Time
open Finset Price
open scoped Classical
noncomputable section

theorem gross_le {P : Type} (H : History P) (L : ℕ → ℝ) (t : ℕ) :
    gross H L t ≤ (t:ℝ)*(2*rho) := by
  have c : (closings H t).card ≤ t := (card_le_card (filter_subset _ _)).trans_eq (card_range _)
  have p : 0 ≤ rho := by norm_num [rho]
  rw [Time.gross,withdrawal,deposit,← sum_add_distrib]
  calc
    _ ≤ ∑ _ ∈ closings H t, 2*rho := by
      refine sum_le_sum (fun k _ => ?_)
      rw [two_mul]
      apply add_le_add (payout_range _ _ _ _).2
      rw [lastPart]
      split
      · exact max_le (sub_le_self _ (betaPos.le.trans (initial_range _).1)) p
      exact p
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast c) (by positivity)

#print axioms gross_le
end
end Aloha.Time
