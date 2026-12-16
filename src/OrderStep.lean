import ActiveStep

/-! Exact balance of the previously active orders in one step.
The survivor is created by the orientation whose first packet
is delivered, once and only once. -/
namespace Aloha.Tape
open Geometry Finset Poisson Time Shape
open scoped Classical
noncomputable section

variable {K : Type} [Fintype K] (D : Tape K) (t i : ℕ) (w : K → ℝ)

def valueAt (k l : K) (x : Multiset K) :=
  if D.active t i k l x then (D.rect t i x).price (part w (D.U t)) else 0

def creates (k l : K) (x : Multiset K) :=
  D.active t i k l x ∧ k ∈ (D.rect t i x).S ∧
  k ∈ D.ask t ∧ l ∉ D.ask t ∧ Poisson.count (D.ask t) x = 0

def starts (k l : K) (x : Multiset K) :=
  if D.creates t i k l x then
    survivorRate ((D.rect t i x).t (part w (D.U t)) (D.ask t)) else 0

variable {D t i} {k l : K} {x : Multiset K}

theorem order_clear (u : i < t) (p : D.active t i k l x)
    (m : D.Matches (t+1) (k ::ₘ l ::ₘ x)) (a : k ∉ D.ask t) (b : l ∉ D.ask t)
    (g : Poisson.count (D.ask t) x ≤ 1) :
    D.valueAt (t+1) i w k l x =
      ((D.rect t i x).outside (D.ask t)).price (part w (D.U t)) := by
  have n : ¬ D.busy t := by
    rw [(Matches.succ.mp m).2,count_one,count_one,if_neg a,if_neg b]
    omega
  have q := (active_next u m).mpr ⟨p,Or.inl (iff_of_false a b)⟩
  rw [valueAt,if_pos q,D.unchanged u (Or.inl n),D.next_clear n,Box.price_clear]

theorem order_hit (u : i < t) (p : D.active t i k l x)
    (m : D.Matches (t+1) (k ::ₘ l ::ₘ x)) (a : k ∈ D.ask t) (b : l ∈ D.ask t)
    (g : Poisson.count (D.ask t) x ≤ 1) :
    D.valueAt (t+1) i w k l x =
      ((D.rect t i x).inside (D.ask t) (decide (Poisson.count (D.ask t) x = 1))).price
        (part w (D.U t)) := by
  have n : D.busy t := by
    rw [(Matches.succ.mp m).2,count_one,count_one,if_pos a,if_pos b]
    omega
  have q := (active_next u m).mpr ⟨p,Or.inl (iff_of_true a b)⟩
  rw [valueAt,if_pos q,D.next_busy n]
  rcases Nat.eq_zero_or_pos (Poisson.count (D.ask t) x) with e|e
  · rw [D.repeat_step u n e,e]
    rfl
  have z : Poisson.count (D.ask t) x = 1 := by omega
  rw [D.triple_step u n z,z]
  rfl

theorem order_cut (u : i < t) (m : D.Matches (t+1) (k ::ₘ l ::ₘ x))
    (p : ¬ (k ∈ D.ask t ↔ l ∈ D.ask t)) (g : Poisson.count (D.ask t) x ≤ 1) :
    D.valueAt (t+1) i w k l x = 0 := by
  apply if_neg
  intro q
  have := ((active_next u m).mp q).2.resolve_left p
  omega

theorem order_many (u : i < t) (p : D.active t i k l x)
    (m : D.Matches (t+1) (k ::ₘ l ::ₘ x)) (g : 2 ≤ Poisson.count (D.ask t) x) :
    D.valueAt (t+1) i w k l x = (D.rect t i x).price (part w (D.U t)) := by
  have n : D.busy t := by
    rw [(Matches.succ.mp m).2,count_one,count_one]
    omega
  rw [valueAt,if_pos ((active_next u m).mpr ⟨p,Or.inr g⟩),D.unchanged u (Or.inr g),D.next_busy n]

theorem order_balance (u : i < t) (c : D.Clean (t+1))
    (m : D.Matches (t+1) (k ::ₘ l ::ₘ x)) :
    D.valueAt t i w k l x = D.valueAt (t+1) i w k l x + D.starts t i w k l x +
      (if D.active t i k l x then D.orderLoss t i w k l x else 0) := by
  by_cases p : D.active t i k l x
  · obtain ⟨r,s⟩ := p.rectangles (Matches.succ.mp m).1
    rw [valueAt,if_pos p,if_pos p,D.loss_formula c,Box.decrease]
    by_cases g : Poisson.count (D.ask t) x ≤ 1
    · by_cases a : k ∈ D.ask t
      · by_cases b : l ∈ D.ask t
        · rw [order_hit w u p m a b g]
          rcases (show Poisson.count (D.ask t) x = 0 ∨ Poisson.count (D.ask t) x = 1 by omega)
            with e|e <;> simp [e,starts,creates,b,byCount,Box.at_pair _ _ _ r s,a]
        rw [order_cut w u m (by tauto) g]
        rcases (show Poisson.count (D.ask t) x = 0 ∨ Poisson.count (D.ask t) x = 1 by omega)
          with e|e <;> simp [e,starts,creates,p,b,byCount,Box.at_pair _ _ _ r s,a]
      by_cases b : l ∈ D.ask t
      · rw [order_cut w u m (by tauto) g]
        simp [starts,creates,a,byCount,Box.at_pair _ _ _ r s,b]
        intro e f
        omega
      rw [order_clear w u p m a b g]
      rcases (show Poisson.count (D.ask t) x = 0 ∨ Poisson.count (D.ask t) x = 1 by omega)
        with e|e <;> simp [e,starts,creates,a,byCount,Box.at_pair _ _ _ r s,b]
    rw [order_many w u p m (by omega)]
    simp [starts,creates,byCount,show Poisson.count (D.ask t) x ≠ 0 by omega,
      show Poisson.count (D.ask t) x ≠ 1 by omega]
  have z : ¬ D.active (t+1) i k l x := fun v => p (v.past u)
  simp [p,z,valueAt,starts,creates]

#print axioms order_balance
end
end Aloha.Tape
