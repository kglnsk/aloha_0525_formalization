import BothVolumes

/-! Charge the exceptional pairs and the disjoint continuations with
3, 4 and 5 points. All levels above 5 remain in the comparison. -/
namespace Aloha.Poisson
open Geometry Finset Price Pricing Scalar
open scoped Classical
noncomputable section

variable {K : Type} [Fintype K] {w : K → ℝ} {a b h d r p c : ℝ} {n : Profile}
  {f : Multiset K → ℝ} {E D R : Finset K}

theorem vol_nonpos (wn : 0 ≤ w) {k : ℕ} (u : ∀ x, lives w x → x.card = k → f x ≤ 0) :
    vol w k f ≤ 0 := by
  apply (vol_mono (g:=fun _ => 0) wn u).trans_eq
  rw [vol_const,zero_mul]

theorem truncate_le (wn : 0 ≤ w) (bf : Bdd f) (N : ℕ)
    (u : ∀ x, lives w x → N ≤ x.card → f x ≤ 0) :
    U w f ≤ ∑ j ∈ range N, vol w j f := by
  rw [trunc wn bf N]
  exact add_le_of_nonpos_right (tsum_nonpos fun _ =>
    vol_nonpos wn (fun x hx c => u x hx (by omega)))

theorem event_le (wn : 0 ≤ w) {k : ℕ} {A : Multiset K → Prop}
    (u : ∀ x, lives w x → x.card = k → f x ≤ if A x then d else 0) :
    vol w k f ≤ d*vol w k (ind A) := by
  rw [← vol_mul]
  apply vol_mono wn
  intro x hx c
  simpa only [ind,mul_ite,mul_one,mul_zero] using u x hx c

def pairExcess (a b p r h : ℝ) (n : Profile) :=
  Z2 a b h n + 2*extra a n*b - (n.sigma+dotG a n/4)*(p+r)

structure BothCap (w : K → ℝ) (D R : Finset K) (f : Multiset K → ℝ)
    (a b p r h : ℝ) (n : Profile) : Prop where
  low : ∀ x, lives w x → x.card < 2 → f x ≤ 0
  pair : ∀ x, lives w x → x.card = 2 →
    f x ≤ if both D R x then pairExcess a b p r h n else 0
  triple : ∀ x, lives w x → x.card = 3 →
    f x ≤ if both D R x then
      (if Within (D ∪ R) x then initial a else upper a+n.G1/2)-h else 0
  many : ∀ x, lives w x → 4 ≤ x.card → f x ≤ if both D R x then -h else 0

def awayTotal (a b p r h : ℝ) (n : Profile) :=
  TwoClasses.away p r b (a-b) (Z2 a b h n) n.sigma (extra a n) (dotG a n) h
    (initial a) (upper a) n.G1

theorem both_away (wn : 0 ≤ w) (eq : size w = a-b) (u : len w D = p) (v : len w R = r)
    (q : Disjoint D R) (bf : Bdd f) (hn : 0 ≤ h) (s : BothCap w D R f a b p r h n) :
    U w f ≤ awayTotal a b p r h n := by
  have t := truncate_le wn bf 6 (fun x l e =>
    (s.many x l (by omega)).trans (by split <;> linarith))
  rw [show (6:ℕ) = 5+1 by rfl,sum_range_succ,sum_range_succ,sum_range_succ,
    sum_range_succ,sum_range_succ,sum_range_one] at t
  obtain ⟨z2,z3,z4,z5⟩ := levels_both eq u v q
  have l0 := vol_nonpos (f:=f) (k:=0) wn (fun x l e => s.low x l (by omega))
  have l1 := vol_nonpos (f:=f) (k:=1) wn (fun x l e => s.low x l (by omega))
  have l2 := event_le wn s.pair
  have l4 := event_le (f:=f) (k:=4) (A:=both D R) (d:= -h) wn
    (fun x l e => s.many x l e.ge)
  have l5 := event_le (f:=f) (k:=5) (A:=both D R) (d:= -h) wn
    (fun x l e => s.many x l (by omega))
  let C := upper a+n.G1/2
  have l3 : vol w 3 f ≤ vol w 3 (fun x =>
      (C-h)*ind (both D R) x +
      (initial a-C)*(ind (Within (D ∪ R)) x * ind (both D R) x)) := by
    refine vol_mono wn fun x l e => (s.triple x l e).trans_eq ?_
    by_cases m : both D R x <;> by_cases y : Within (D ∪ R) x <;>
      simp [ind,m,y,C]
  rw [vol_plus,vol_mul,vol_mul,z3,triple_both w u v q] at l3
  rw [z2,pairExcess] at l2
  rw [z4] at l4
  rw [z5] at l5
  unfold C at l3
  unfold awayTotal TwoClasses.away
  linarith only [t,l0,l1,l2,l3,l4,l5]

#print axioms both_away
end
end Aloha.Poisson
