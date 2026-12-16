import SurvivorDrop

/-! Conditional Mecke identities with the actual public word included.
Combine the survivor integral with its insertion term. -/
namespace Aloha
open Geometry Finset Poisson Time Price Shape
open scoped Classical
noncomputable section

variable {K I J : Type} [Fintype K] {D : Tape K} {t i : ℕ} {W : Reference.Word K J I}
  {w : K → ℝ}

theorem Poisson.bdd_range {A : Type} {g : A → ℝ} {M : ℝ} (p : 0 ≤ M)
    (h : ∀ a, 0 ≤ g a ∧ g a ≤ M) : Bdd g :=
  ⟨M,p,fun a => by rw [abs_of_nonneg (h a).1]; exact (h a).2⟩

namespace Reference.Word

theorem pair_integral (W : Word K J I) (wn : 0 ≤ w)
    {f g : K → K → Multiset K → ℝ}
    (a : ∀ k j, Bdd (f k j)) (b : ∀ k j, Bdd (g k j))
    (h : ∀ k x, lives w x →
      (∑ l, w l * (ind W.TrueWord (k ::ₘ l ::ₘ x) * f k l x)) ≤
       ∑ l, w l * (ind W.TrueWord (k ::ₘ l ::ₘ x) * g k l x)) :
    W.integral w (pairs f) ≤ W.integral w (pairs g) := by
  simp only [integral,pair_restore]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply compare_pairs wn
  · exact fun k j => (Bdd.indicator _).mul (a k j)
  · exact fun k j => (Bdd.indicator _).mul (b k j)
  exact fun x u => sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (h k x u) (wn k)

theorem pick_integral (W : Word K J I) (wn : 0 ≤ w)
    {g : K → Multiset K → ℝ} (a : ∀ k, Bdd (g k)) :
    W.integral w (pick g) = Real.exp (-size w) *
      U w (fun x => ∑ k, w k * (ind W.TrueWord (k ::ₘ x) * g k x)) := by
  simp only [integral,pick_restore]
  exact congrArg (Real.exp (-size w) * ·) (integrated_pick wn (g:=fun k y =>
    ind W.TrueWord (k ::ₘ y) * g k y) (fun k => (Bdd.indicator _).mul (a k)))

end Reference.Word
namespace Tape.Represents

theorem survivor_at (p : D.Represents t W) (c : D.Clean (t+1)) (wn : 0 ≤ w) (i : ℕ) :
    W.integral w (pairs (D.soloLoss t i w)) ≤
    W.integral w (pairs (D.soloPaid t i W w)) + W.integral w (pairs (D.insertFund t i w)) := by
  rw [← W.integral_plus w wn (D.paid_bdd t i W wn) (D.insert_bdd t i wn)]
  simp_rw [← pairs_add]
  apply W.pair_integral wn
  · exact fun k l => bdd_range sp.le (D.solo_loss_range t i wn k l)
  · exact fun k l => (bdd_range sp.le (solo_paid_range wn k l)).add
      (bdd_range (mul_nonneg (len_nn wn _) (div_nonneg sp.le rp.le)) (insert_range wn k l))
  exact fun k x _ => p.one_survivor c wn i k x

theorem survivor_integral (p : D.Represents t W) (c : D.Clean (t+1)) (wn : 0 ≤ w) :
    W.integral w (D.soloDebit t w) ≤
    W.integral w (D.soloBill t W w) + W.integral w (D.insertBill t w) := by
  unfold soloDebit soloBill insertBill
  rw [W.integral_sum _ _ (fun j => D.solo_loss_bdd t j wn) wn,
      W.integral_sum _ _ (fun j => D.paid_bdd t j W wn) wn,
      W.integral_sum _ _ (fun j => D.insert_bdd t j wn) wn,← sum_add_distrib]
  exact sum_le_sum fun j _ => p.survivor_at c wn j

#print axioms survivor_integral
end Tape.Represents
end
end Aloha
