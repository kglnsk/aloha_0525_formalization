import SurvivorBalance

/-! Uniform integrability and terminal value of the two potentials. -/
namespace Aloha
open Geometry Finset Poisson Time Price Shape
open scoped Classical
noncomputable section

namespace Poisson
variable {K : Type} {S : Finset K} {g : K → K → Multiset K → ℝ} {M : ℝ}

theorem pairs_bdd (mn : 0 ≤ M) (h : ∀ k j x, 0 ≤ g k j x ∧ g k j x ≤ M)
    (q : ∀ k j x, g k j x ≠ 0 → onlyTwo S k j x) : Bdd (pairs g) :=
  ⟨2*M,by positivity,pair_bound S mn (fun k j x => by
    rw [abs_of_nonneg (h k j x).1]; exact (h k j x).2) q⟩

end Poisson
namespace Tape
variable {K J I : Type} [Fintype K] (D : Tape K) (t i : ℕ) {w : K → ℝ} (wn : 0 ≤ w)

theorem solo_value_range (wn : 0 ≤ w) (k l : K) (x : Multiset K) :
    0 ≤ D.soloValue t i w k l x ∧ D.soloValue t i w k l x ≤ solo := by
  unfold soloValue
  split
  · exact rate_range (len_nn wn _)
  exact ⟨le_rfl,sp.le⟩

theorem solo_loss_range (wn : 0 ≤ w) (k l : K) (x : Multiset K) :
    0 ≤ D.soloLoss t i w k l x ∧ D.soloLoss t i w k l x ≤ solo := by
  unfold soloLoss
  split
  · split
    · rw [sub_zero]
      exact rate_range (len_nn wn _)
    exact ⟨sub_nonneg.mpr (rate_mono (len_nn wn _) (len_le wn sdiff_subset)),
      (sub_le_self _ (rate_range (len_nn wn _)).1).trans (rate_range (len_nn wn _)).2⟩
  exact ⟨le_rfl,sp.le⟩

theorem solo_loss_bdd (wn : 0 ≤ w) :
    Bdd (pairs (D.soloLoss t i w)) := by
  refine pairs_bdd (S:=D.ask i) sp.le (D.solo_loss_range t i wn) ?_
  intro k j x h
  by_contra v
  exact h (if_neg fun e => v e.1.two)

theorem solo_debit_bdd (wn : 0 ≤ w) : Bdd (D.soloDebit t w) :=
  Bdd.sum_fin _ fun j _ => D.solo_loss_bdd t j wn

theorem assets_range (wn : 0 ≤ w) (x : Multiset K) :
    0 ≤ D.assets t w x ∧ D.assets t w x ≤ (delta+2*solo)*t := by
  have g (i : ℕ) : |pairs (D.soloValue t i w) x| ≤ 2*solo := by
    apply pair_bound (D.ask i) sp.le
    · intro k l y
      have q := D.solo_value_range t i wn k l y
      rw [abs_of_nonneg q.1]
      exact q.2
    exact fun k l y h => alone.two (by by_contra v; exact h (if_neg v))
  have p := D.capital_range t wn x
  constructor
  · exact add_nonneg p.1 (sum_nonneg fun j _ => pick_nn (fun k _ =>
      pick_nn (fun l y => (D.solo_value_range t j wn k l y).1) _) _)
  have f := sum_le_sum (s:=range t) (fun j _ => (abs_le.mp (g j)).2)
  rw [sum_const,card_range,nsmul_eq_mul] at f
  unfold assets survivors
  linarith only [f,p.2]

theorem assets_bdd (wn : 0 ≤ w) : Bdd (D.assets t w) := by
  refine ⟨(delta+2*solo)*t,mul_nonneg (add_nonneg dp.le (by have := sp; positivity))
    (Nat.cast_nonneg _),fun x => ?_⟩
  rw [abs_of_nonneg (D.assets_range t wn x).1]
  exact (D.assets_range t wn x).2

variable {D t} {P : Reference.Word K J I} {z : Multiset K}

theorem Represents.over_pending (p : D.Represents t P) (u : P.Over w)
    (l : lives w z) {k : K} (h : k ∈ z) : ¬ D.pending t k := by
  intro q
  have g := D.memU.mpr q
  rcases u.1 k (l k h) with a|⟨d,a⟩
  · exact disjoint_left.mp p.region.1 g a
  exact disjoint_left.mp (p.region.2 d) g a

theorem Represents.asset_end (p : D.Represents t P) (u : P.Over w) (l : lives w z) :
    D.assets t w z = 0 := by
  rw [assets,p.finished u l,zero_add]
  apply sum_eq_zero
  intro j _
  rw [← pairs_nil z]
  apply pairs_congr
  rintro k b y rfl
  apply if_neg
  exact fun q => p.over_pending u l (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
    q.pending

#print axioms assets_range
#print axioms Represents.asset_end
end Tape
end
end Aloha
