import InsertTriple

/-! A charge on a triple determines all three labels. In particular
there is at most one inverse deletion at that triple. -/
namespace Aloha
open Geometry Finset Poisson Time Price Shape
open scoped Classical
noncomputable section

namespace Poisson
variable {K P : Type}

theorem unique_sum (s : Finset P) (f : P → ℝ) (E : P → Prop) {r : ℝ} (n : 0 ≤ r)
    (u : ∀ a b, E a → E b → a = b)
    (g : ∀ a ∈ s, f a ≤ if E a then r else 0) :
    ∑ a ∈ s, f a ≤ if ∃ a, E a then r else 0 := by
  apply (sum_le_sum g).trans
  split
  · next h =>
      obtain ⟨a,p⟩ := h
      by_cases q : a ∈ s
      · rw [sum_eq_single_of_mem a q,if_pos p]
        exact fun b _ d => if_neg (fun e => d (u b a e p))
      rw [sum_eq_zero]
      · exact n
      exact fun b h => if_neg (fun e => q ((u b a e p) ▸ h))
  next h => exact (sum_eq_zero (fun a _ => if_neg (fun e => h ⟨a,e⟩))).le

theorem pick_limited (S : Finset K) (m : ℕ) {r : ℝ} (n : 0 ≤ r)
    {f : K → Multiset K → ℝ} (h : ∀ k x, 0 ≤ f k x ∧ f k x ≤ r)
    (q : ∀ k x, f k x ≠ 0 → k ∈ S ∧ count S (k ::ₘ x) ≤ m) :
    Bdd (pick f) := by
  refine ⟨m*r,mul_nonneg (Nat.cast_nonneg _) n,fun x => ?_⟩
  rw [abs_of_nonneg (pick_nn (fun k y => (h k y).1) x)]
  by_cases e : count S x ≤ m
  · have g : pick f x ≤ pick (fun k _ => r*(if k ∈ S then (1:ℝ) else 0)) x := by
      apply pick_mono
      intro k _
      split
      · rw [mul_one]
        exact (h _ _).2
      next a =>
        rw [mul_zero]
        exact le_of_eq (by_contra fun b => a (q _ _ b).1)
    rw [pick_scale,pick_mass,mul_comm] at g
    exact g.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast e) n)
  have z : pick f x = pick (fun _ _ => 0) x := by
    apply pick_congr
    intro k j
    by_contra v
    have := (q _ _ v).2
    rw [Multiset.cons_erase j] at this
    exact e this
  rw [z,pick_nil]
  exact mul_nonneg (Nat.cast_nonneg _) n

end Poisson
namespace Tape
variable {K P J I : Type} [Fintype K] {D : Tape K} {i t : ℕ}
  {W : Reference.Word K J I} {w : K → ℝ}

theorem restored_bdd (D : Tape K) (t i : ℕ) : Bdd (pick (D.restore t i)) := by
  have n := div_nonneg sp.le rp.le
  apply pick_limited (D.ask i) 3 (mul_nonneg (zero_le_two (α:=ℝ)) n)
  · intro v x
    have h (k l : K) (y : Multiset K) :
        0 ≤ D.onInsertion t i v k l y ∧ D.onInsertion t i v k l y ≤ solo/rad := by
      unfold onInsertion
      split <;> simp [n]
    refine ⟨pick_nn (fun k _ => pick_nn (fun l y => (h k l y).1) _) _,?_⟩
    apply (le_abs_self _).trans
    apply pair_bound (D.ask i) n
    · intro k l y
      rw [abs_of_nonneg (h k l y).1]
      exact (h k l y).2
    exact fun _ _ _ a => by_contra (fun b => a (if_neg (fun e => b e.1.two)))
  intro v x q
  by_contra e
  apply q
  rw [restore,← pairs_nil x]
  apply pairs_congr
  rintro k l y rfl
  apply if_neg
  intro h
  have p := h.1.1.1.must (solo_mem.mp (mem_sdiff.mp h.2.2.2).1).1
  apply e
  obtain ⟨a,b,c⟩ := h.1.two
  exact ⟨p,by rw [count_one,count_one,count_one,if_pos p,if_pos a,if_pos b,c]⟩

theorem second_bill_bdd (D : Tape K) (t : ℕ) : Bdd (D.secondBill t) :=
  Bdd.sum_fin _ fun j _ => D.restored_bdd t j

theorem Represents.inverse (p : D.Represents t W) (wn : 0 ≤ w) :
    W.integral w (D.insertBill t w) = W.integral w (D.secondBill t) := by
  unfold insertBill secondBill
  rw [W.integral_sum _ _ (fun j => D.insert_bdd t j wn) wn,
      W.integral_sum _ _ (D.restored_bdd t) wn]
  exact sum_congr rfl fun j _ => (p.insert_integral wn j).symm

variable [Fintype P] {loc : P → K}

theorem Matches.restored_le (m : D.Matches t (cloud univ loc)) (cl : D.Clean (t+1)) (i : ℕ) :
    pick (D.restore t i) (cloud univ loc) ≤
      if SecondDue (D.history loc) i t then solo/rad else 0 := by
  let E := LastOut (D.history loc) i t
  have n := div_nonneg sp.le rp.le
  simp only [restore,cloud_pick,cloud_pairs]
  rw [show SecondDue (D.history loc) i t ↔ ∃ c a b, E a b c by
    exact ⟨fun ⟨a,b,c,h⟩ => ⟨c,a,b,h⟩,fun ⟨c,a,b,h⟩ => ⟨a,b,c,h⟩⟩]
  apply unique_sum _ _ (fun c => ∃ a b, E a b c) n
  · rintro c d ⟨_,_,p⟩ ⟨_,_,q⟩
    exact (p.unique q).2.2
  intro c _
  apply unique_sum _ _ (fun a => ∃ b, E a b c) n
  · rintro a x ⟨_,p⟩ ⟨_,q⟩
    exact (p.unique q).1
  intro a ac
  apply unique_sum _ _ (fun b => E a b c) n
  · exact fun _ _ p q => (p.unique q).2.1
  intro b g
  have ab := (mem_erase.mp g).1.symm
  have bc := (mem_erase.mp (mem_erase.mp g).2).1
  have d := (mem_erase.mp ac).1
  unfold onInsertion
  split
  · next h =>
      have u : E a b c := h.last (three_eq loc d ab.symm bc) m cl ab d bc
      rw [if_pos u]
  split <;> simp [n]

theorem Matches.second_charge (m : D.Matches t (cloud univ loc)) (cl : D.Clean (t+1)) :
    D.secondBill t (cloud univ loc) ≤ secondCost (D.history loc) t :=
  sum_le_sum fun i _ => m.restored_le cl i

theorem Represents.survivors_paid (p : D.Represents t W) (c : D.Clean (t+1)) (wn : 0 ≤ w) :
    W.integral w (D.soloDebit t w) ≤
      W.integral w (D.soloBill t W w) + W.integral w (D.secondBill t) := by
  rw [← p.inverse wn]
  exact p.survivor_integral c wn

#print axioms Represents.survivors_paid
#print axioms Matches.second_charge
end Tape
end
end Aloha
