import MeckeIntegral

/-! Compare whole incidence sums by their insertion integrals. The
undetermined input multiset can have any cardinality. -/
namespace Aloha.Poisson
open Finset
noncomputable section

variable {K : Type} [Fintype K] {w : K → ℝ} {a b : Multiset K → ℝ}

theorem finite_add (p : FiniteMean w a) (q : FiniteMean w b) :
    FiniteMean w (fun x => a x+b x) ∧ U w (fun x => a x+b x) = U w a + U w b := by
  have t := (Summable.hasSum p).add (Summable.hasSum q)
  simp_rw [← vol_plus] at t
  exact ⟨t.summable,t.tsum_eq⟩

theorem finite_mono (wn : 0 ≤ w) (p : FiniteMean w a) (q : FiniteMean w b)
    (h : ∀ x, lives w x → a x ≤ b x) : U w a ≤ U w b :=
  Summable.tsum_le_tsum (fun _ => vol_mono wn (fun x z _ => h x z)) p q

theorem finite_pick (wn : 0 ≤ w) {g : K → Multiset K → ℝ} (b : ∀ k, Bdd (g k)) :
    FiniteMean w (pick g) :=
  (picked (w:=w) (f:=g) fun k => summable wn (b k)).summable

theorem finite_pairs (wn : 0 ≤ w) {g : K → K → Multiset K → ℝ}
    (b : ∀ i j, Bdd (g i j)) : FiniteMean w (pairs g) :=
  (paired (w:=w) (g:=g) fun i j => summable wn (b i j)).summable

theorem integral_pair_bdd {g : K → K → Multiset K → ℝ} (w : K → ℝ)
    (b : ∀ k j, Bdd (g k j)) :
    Bdd (fun x => ∑ k, w k*(∑ j, w j*g k j x)) :=
  Bdd.sum_fin _ fun k _ => (bdd_const _).mul
    (Bdd.sum_fin _ fun j _ => (bdd_const _).mul (b k j))

theorem compare_pairs (wn : 0 ≤ w) {f g : K → K → Multiset K → ℝ}
    (bf : ∀ k j, Bdd (f k j)) (bg : ∀ k j, Bdd (g k j))
    (h : ∀ x, lives w x → (∑ k, w k*(∑ j, w j*f k j x)) ≤
      ∑ k, w k*(∑ j, w j*g k j x)) : U w (pairs f) ≤ U w (pairs g) := by
  rw [integrated_pairs wn bf,integrated_pairs wn bg]
  exact U_mono wn (integral_pair_bdd w bf) (integral_pair_bdd w bg) h

theorem compare_pick (wn : 0 ≤ w) {f g : K → Multiset K → ℝ}
    (bf : ∀ k, Bdd (f k)) (bg : ∀ k, Bdd (g k))
    (h : ∀ x, lives w x → (∑ k, w k*f k x) ≤ ∑ k, w k*g k x) :
    U w (pick f) ≤ U w (pick g) := by
  rw [integrated_pick wn bf,integrated_pick wn bg]
  exact U_mono wn (Bdd.sum_fin _ fun _ _ => (bdd_const _).mul (bf _))
    (Bdd.sum_fin _ fun _ _ => (bdd_const _).mul (bg _)) h

end
end Aloha.Poisson
