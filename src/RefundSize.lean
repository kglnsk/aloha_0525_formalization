import RefundIntegral

/-! A bound that does not grow with the total number of packets.
A nonzero single deletion has to be in a bounded-size past slot. -/
namespace Aloha.Poisson
open Finset
open scoped Classical
noncomputable section

variable {K I : Type}

theorem pick_sum (s : Finset I) (f : I → K → Multiset K → ℝ) (x : Multiset K) :
    pick (fun k z => ∑ i ∈ s, f i k z) x = ∑ i ∈ s, pick (f i) x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s n ih => simp only [sum_insert n,pick_add,ih]

theorem bdd_by {X : Type} {f g : X → ℝ} (b : Bdd g)
    (p : ∀ x, 0 ≤ f x) (h : ∀ x, f x ≤ g x) : Bdd f := by
  obtain ⟨c,n,k⟩ := b
  exact ⟨c,n,fun x => by rw [abs_of_nonneg (p x)]; exact (h x).trans (abs_le.mp (k x)).2⟩

theorem pick_guarded (s : Finset I) (S : I → Finset K) (m : ℕ) {c : ℝ} (n : 0 ≤ c)
    {f : K → Multiset K → ℝ} (h : ∀ k x, 0 ≤ f k x ∧ f k x ≤ c)
    (q : ∀ k x, f k x ≠ 0 → ∃ i ∈ s, k ∈ S i ∧ count (S i) (k ::ₘ x) ≤ m) :
    Bdd (pick f) := by
  let g := fun i k x => if k ∈ S i ∧ count (S i) (k ::ₘ x) ≤ m then c else 0
  have b (i : I) (k : K) (x : Multiset K) : 0 ≤ g i k x ∧ g i k x ≤ c := by
    unfold g
    split <;> simp [n]
  have z (i : I) : Bdd (pick (g i)) := by
    apply pick_limited (S i) m n (b i)
    intro k x h
    exact by_contra fun r => h (if_neg r)
  apply bdd_by (Bdd.sum_fin (f:=fun i => pick (g i)) s (fun i _ => z i))
    (pick_nn (fun k x => (h k x).1))
  intro x
  rw [← pick_sum]
  apply pick_mono
  intro k _
  by_cases a : f k (x.erase k) = 0
  · rw [a]
    exact sum_nonneg fun i _ => (b i _ _).1
  obtain ⟨i,u,l⟩ := q _ _ a
  exact (h k _).2.trans ((show c = g i k (x.erase k) from (if_pos l).symm).trans_le
    (single_le_sum (fun j _ => (b j k _).1) u))

end
end Aloha.Poisson
namespace Aloha.Tape
open Geometry Finset Poisson Time Price
open scoped Classical
noncomputable section

variable {P Q K J I : Type} [Fintype K] {D : Tape K} {t : ℕ} {w : K → ℝ}
  {W : Reference.Word K J I} {x : Multiset K} {u : K}

omit [Fintype K] in
theorem refund_total_bdd (D : Tape K) (t : ℕ) (w : K → ℝ) :
    Bdd (pick (D.refund t w)) := by
  apply pick_guarded (range t) D.ask 3
    (show 0 ≤ mu+nu+rho by norm_num [mu,nu,phi,J,xi,delta,rho]) (D.refund_range t w)
  intro k x h
  obtain ⟨i,l,p,q⟩ := refund_slot h
  exact ⟨i,mem_range.mpr l,p,q.le⟩

#print axioms refund_total_bdd
end
end Aloha.Tape
