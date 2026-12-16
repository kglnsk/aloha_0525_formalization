import PoissonOps
import Mathlib.Data.Multiset.Count

/-! Mecke's identity on the finite partition. Deletion acts on
occurrences, not distinct atom names. Two packets in the same atom
can therefore form either order. -/
namespace Aloha.Poisson
open Finset
open scoped Classical
noncomputable section

variable {K : Type}

def pick (f : K → Multiset K → ℝ) (x : Multiset K) :=
  (x.map (fun k => f k (x.erase k))).sum

def pairs (f : K → K → Multiset K → ℝ) := pick (fun k => pick (f k))

@[simp] theorem pick_zero (f : K → Multiset K → ℝ) : pick f 0 = 0 := by simp [pick]

theorem pick_cons (k : K) (x : Multiset K) (f : K → Multiset K → ℝ) :
    pick f (k ::ₘ x) = f k x + pick (fun j y => f j (k ::ₘ y)) x := by
  rw [pick,Multiset.map_cons,Multiset.sum_cons,Multiset.erase_cons_head,pick]
  congr 2
  refine Multiset.map_congr rfl fun j hj => ?_
  by_cases e : k = j
  · subst k
    rw [Multiset.erase_cons_head,Multiset.cons_erase hj]
  rw [Multiset.erase_cons_tail _ e]

theorem pick_add (f g : K → Multiset K → ℝ) (x : Multiset K) :
    pick (fun k y => f k y + g k y) x = pick f x+pick g x :=
  Multiset.sum_map_add

theorem pick_scale (c : ℝ) (f : K → Multiset K → ℝ) (x : Multiset K) :
    pick (fun k y => c*f k y) x = c*pick f x :=
  Multiset.sum_map_mul_left

theorem pick_mono {f g : K → Multiset K → ℝ} {x : Multiset K}
    (h : ∀ k ∈ x, f k (x.erase k) ≤ g k (x.erase k)) : pick f x ≤ pick g x :=
  Multiset.sum_map_le_sum_map _ _ h

theorem pick_congr {f g : K → Multiset K → ℝ} {x : Multiset K}
    (h : ∀ k ∈ x, f k (x.erase k) = g k (x.erase k)) : pick f x = pick g x :=
  congrArg Multiset.sum (Multiset.map_congr rfl h)

theorem pick_constant (c : ℝ) (x : Multiset K) :
    pick (fun _ _ => c) x = x.card*c := by
  induction x using Multiset.induction_on with
  | empty => simp
  | cons k x ih =>
    rw [pick_cons,ih,Multiset.card_cons,Nat.cast_succ]
    ring

variable [Fintype K]

theorem pick_count (f : K → Multiset K → ℝ) (x : Multiset K) :
    pick f x = ∑ k, (x.count k : ℝ)*f k (x.erase k) := by
  have t (g : K → ℝ) (s : Multiset K) :
      (s.map g).sum = ∑ k, (s.count k : ℝ)*g k := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons k s ih =>
      rw [Multiset.map_cons,Multiset.sum_cons,ih]
      simp only [Multiset.count_cons,Nat.cast_add,add_mul,sum_add_distrib]
      simp [ite_mul,add_comm]
  exact t _ x

theorem vol_pick (w : K → ℝ) (n : ℕ) (f : K → Multiset K → ℝ) :
    vol w (n+1) (pick f) = ∑ k, w k * vol w n (f k) := by
  induction n generalizing f with
  | zero => simp [vol,pick]
  | succ n ih =>
    have t (k : K) :
        vol w (n+1) (fun x => pick f (k ::ₘ x)) =
          vol w (n+1) (f k) + ∑ j, w j*vol w n (fun x => f j (k ::ₘ x)) := by
      simp_rw [pick_cons,vol_plus,ih]
    have r : ∑ k, w k * (∑ j, w j*vol w n (fun x => f j (k ::ₘ x))) =
        ((n:ℝ)+1) * (∑ j, w j*vol w (n+1) (f j)) := by
      simp_rw [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [vol,mul_left_comm ((n:ℝ)+1),mul_div_cancel₀ _ (by positivity),mul_sum]
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
    rw [vol]
    simp_rw [t,mul_add,sum_add_distrib,r,Nat.cast_succ]
    rw [div_eq_iff (by positivity)]
    ring

theorem vol_pairs (w : K → ℝ) (n : ℕ) (f : K → K → Multiset K → ℝ) :
    vol w (n+2) (pairs f) = ∑ k, w k*(∑ j, w j*vol w n (f k j)) := by
  simp only [pairs,vol_pick]

variable {w : K → ℝ} {f : K → Multiset K → ℝ} {g : K → K → Multiset K → ℝ}

def FiniteMean (w : K → ℝ) (H : Multiset K → ℝ) := Summable (fun n => vol w n H)

theorem picked (p : ∀ k, FiniteMean w (f k)) :
    HasSum (fun n => vol w n (pick f)) (∑ k, w k * U w (f k)) := by
  apply (hasSum_nat_add_iff' 1).mp
  simp only [sum_range_one,show vol w 0 (pick f) = 0 from pick_zero _,sub_zero,vol_pick]
  exact hasSum_sum (fun k _ => (Summable.hasSum (p k)).mul_left (w k))

theorem mecke (wn : 0 ≤ w) (b : ∀ k, Bdd (f k)) :
    U w (pick f) = ∑ k, w k*U w (f k) :=
  (picked (w:=w) (f:=f) fun k => summable wn (b k)).tsum_eq

theorem paired (p : ∀ i j, FiniteMean w (g i j)) :
    HasSum (fun n => vol w n (pairs g)) (∑ k, w k*(∑ j, w j*U w (g k j))) := by
  have q (k : K) := picked (w:=w) (f:=g k) (p k)
  have h := picked (w:=w) (f:=fun k => pick (g k)) fun k => (q k).summable
  have r (k : K) : U w (pick (g k)) = _ := (q k).tsum_eq
  simp_rw [r] at h
  exact h

theorem mecke_two (wn : 0 ≤ w) (b : ∀ i j, Bdd (g i j)) :
    U w (pairs g) = ∑ k, w k*(∑ j, w j*U w (g k j)) :=
  (paired (w:=w) (g:=g) fun k j => summable wn (b k j)).tsum_eq

#print axioms mecke
#print axioms mecke_two
end
end Aloha.Poisson
