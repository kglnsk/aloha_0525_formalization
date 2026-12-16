import Mecke
import PoissonWindow

/-! Move the integration over selected points inside the Poisson
integral over the remaining configuration. We only require bounded
kernels, never bounded total packet counts. -/
namespace Aloha.Poisson
open Finset
open scoped Classical
noncomputable section

variable {K A I : Type}

theorem Bdd.sum_fin {f : I → A → ℝ} (s : Finset I) (b : ∀ i ∈ s, Bdd (f i)) :
    Bdd (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact bdd_const _
  | @insert i t hi ih =>
    simp only [sum_insert hi]
    exact (b i (mem_insert_self _ _)).add (ih fun j p => b j (mem_insert_of_mem p))

theorem Bdd.supplied {f : I → A → ℝ} [Fintype I] (b : ∀ i, Bdd (f i)) (g : A → I) :
    Bdd (fun x => f (g x) x) := by
  choose B hn h using b
  refine ⟨∑ i, B i,sum_nonneg fun i _ => hn i,fun x => (h (g x) x).trans ?_⟩
  exact single_le_sum (fun i _ => hn i) (mem_univ _)

theorem Bdd.finite [Fintype I] (g : A → I) (f : I → ℝ) :
    Bdd (fun x => f (g x)) :=
  Bdd.supplied (f:=fun i _ => f i) (fun _ => bdd_const _) g

variable [Fintype K] {w : K → ℝ} {f : I → Multiset K → ℝ}

theorem integrate_sum (wn : 0 ≤ w) (s : Finset I) (r : I → ℝ) (b : ∀ i, Bdd (f i)) :
    U w (fun x => ∑ k ∈ s, r k*f k x) = ∑ k ∈ s, r k*U w (f k) := by
  rw [U_sum wn _ (fun k x => r k*f k x) (fun k _ => (bdd_const _).mul (b k))]
  exact sum_congr rfl fun _ _ => U_mul _ _ _

theorem integrated_pick (wn : 0 ≤ w) {g : K → Multiset K → ℝ} (b : ∀ k, Bdd (g k)) :
    U w (pick g) = U w (fun x => ∑ k, w k*g k x) := by
  rw [mecke wn b,integrate_sum wn _ _ b]

theorem integrated_pairs (wn : 0 ≤ w) {g : K → K → Multiset K → ℝ}
    (b : ∀ k j, Bdd (g k j)) :
    U w (pairs g) = U w (fun x => ∑ k, w k*(∑ j, w j*g k j x)) := by
  have t (k : K) : Bdd (fun x => ∑ j, w j*g k j x) :=
    Bdd.sum_fin _ fun j _ => (bdd_const (w j)).mul (b k j)
  rw [mecke_two wn b,integrate_sum wn _ _ t]
  exact sum_congr rfl fun k _ => congrArg (w k * ·) (integrate_sum wn univ w (b k)).symm

theorem pick_le (wn : 0 ≤ w) {g : K → Multiset K → ℝ}
    (b : ∀ k, Bdd (g k)) {F : Multiset K → ℝ} (bf : Bdd F)
    (bound : ∀ x, lives w x → ∑ k, w k*g k x ≤ F x) : U w (pick g) ≤ U w F := by
  rw [integrated_pick wn b]
  exact U_mono wn (Bdd.sum_fin _ fun k _ => (bdd_const _).mul (b k)) bf bound

theorem pairs_le (wn : 0 ≤ w) {g : K → K → Multiset K → ℝ}
    (b : ∀ k j, Bdd (g k j)) {F : Multiset K → ℝ} (bf : Bdd F)
    (bound : ∀ x, lives w x → ∑ k, w k*(∑ j, w j*g k j x) ≤ F x) :
    U w (pairs g) ≤ U w F := by
  rw [integrated_pairs wn b]
  exact U_mono wn (Bdd.sum_fin _ fun k _ => (bdd_const _).mul
    (Bdd.sum_fin _ fun j _ => (bdd_const _).mul (b k j))) bf bound

omit [Fintype K] in
theorem pick_restore (g : K → Multiset K → ℝ) (f : Multiset K → ℝ) (x : Multiset K) :
    f x*pick g x = pick (fun k y => f (k ::ₘ y)*g k y) x := by
  rw [← pick_scale]
  exact pick_congr fun k hk => by rw [Multiset.cons_erase hk]

omit [Fintype K] in
theorem pair_restore (g : K → K → Multiset K → ℝ) (f : Multiset K → ℝ) (x : Multiset K) :
    f x*pairs g x = pairs (fun k j y => f (k ::ₘ j ::ₘ y)*g k j y) x := by
  rw [pairs,pairs,pick_restore]
  exact pick_congr fun k _ => pick_restore (g k) (fun y => f (k ::ₘ y)) _

#print axioms integrated_pairs
end
end Aloha.Poisson
