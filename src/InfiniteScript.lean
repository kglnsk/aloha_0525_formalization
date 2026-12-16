import JointRun

/-! Queries on the whole half-line, including unbounded sets and
sets of infinite intensity. A collision needs just two witnesses
in a finite prefix. The stabilization argument is pathwise. -/
namespace Aloha.Access
open Finset Poisson
open scoped Classical
noncomputable section

variable {K L X : Type}

open Filter

theorem take_mono (S : Set X) {x y : Multiset X} (h : x ≤ y) :
    takeSet S x ≤ takeSet S y := Multiset.filter_le_filter _ h

namespace Script

/-- An increasing sequence of finite multisets represents its union
with multiplicities. Only the clipped count in a query matters. -/
def onUnion : Script X → (ℕ → Multiset X) → Outcome X
  | .stop, _ => ⟨0,0,Set.univ⟩
  | .ask S l m r, x =>
    let k := fun i => (takeSet S (x i)).card
    if ∀ i, k i = 0 then
      Outcome.thenRun ⟨1,0,Sᶜ⟩ (l.onUnion (fun i => takeSet Sᶜ (x i)))
    else if ∀ i, k i ≤ 1 then
      Outcome.thenRun ⟨1,1,Sᶜ⟩ (m.onUnion (fun i => takeSet Sᶜ (x i)))
    else Outcome.thenRun ⟨1,0,Set.univ⟩ (r.onUnion x)

theorem stabilizes (s : Script X) {x : ℕ → Multiset X} (a : Monotone x) :
    ∀ᶠ i in atTop, s.run (x i) = s.onUnion x := by
  induction s generalizing x with
  | stop => exact Eventually.of_forall fun _ => rfl
  | ask S l m r il im ir =>
    let k := fun i => (takeSet S (x i)).card
    have d : Monotone k := fun _ _ h => Multiset.card_le_card (take_mono S (a h))
    have v : Monotone (fun i => takeSet Sᶜ (x i)) := fun _ _ h => take_mono _ (a h)
    by_cases p : ∀ i, k i = 0
    · filter_upwards [il v] with i ti
      simp only [run,onUnion,show (takeSet S (x i)).card = 0 from p i,if_true,ti]
      rw [if_pos p]
    obtain ⟨j,hj⟩ := not_forall.mp p
    by_cases u : ∀ i, k i ≤ 1
    · filter_upwards [im v,eventually_ge_atTop j] with i ti ji
      have z : (takeSet S (x i)).card = 1 := by
        change k i = 1; have := d ji; have := u i; omega
      simp only [run,onUnion,z,one_ne_zero,if_false,if_true,ti]
      rw [if_neg p,if_pos u]
    obtain ⟨b,hb⟩ := not_forall.mp u
    filter_upwards [ir a,eventually_ge_atTop b] with i ti bi
    have z : 1 < (takeSet S (x i)).card := lt_of_lt_of_le (lt_of_not_ge hb) (d bi)
    rw [run,onUnion]
    dsimp only
    rw [if_neg (by omega : (takeSet S (x i)).card ≠ 0),if_neg (Ne.symm z.ne),
      if_neg p,if_neg u,ti]

end Script
end
end Aloha.Access

namespace Aloha.Reference
open MeasureTheory Access Poisson Finset
open scoped ENNReal Classical
noncomputable section

variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω]
variable {Y : Type} [MeasurableSpace Y]

open Filter Topology
namespace Stopped
variable (p : Stopped X) (x : ℕ → Multiset X)

/-- The pathwise time and successes on a fixed, possibly infinite,
input, stopped by the public rule or at the cap n. -/
def timeAt (n : ℕ) : ℝ := ((p.cut n []).onUnion x).slots
def winsAt (n : ℕ) : ℝ := ((p.cut n []).onUnion x).wins

theorem finite_path (a : Monotone x) (n : ℕ) :
    ∀ᶠ i in atTop, (p.cut n []).time (x i) = p.timeAt x n ∧
      (p.cut n []).delivered (x i) = p.winsAt x n := by
  filter_upwards [(p.cut n []).stabilizes a] with i hi
  simp only [Script.time,Script.delivered,timeAt,winsAt,hi,and_self]

theorem path_bounds (a : Monotone x) (n : ℕ) :
    0 ≤ p.winsAt x n ∧ p.winsAt x n ≤ p.timeAt x n ∧ p.timeAt x n ≤ n := by
  obtain ⟨i,u,v⟩ := (p.finite_path x a n).exists
  rw [← u,← v]
  exact ⟨Script.wins_nn _ _, Script.wins_le _ _,p.path_time _ _⟩

theorem steps (n : ℕ) (h : History) (z : Multiset X) :
    (p.cut n h).time z ≤ (p.cut (n+1) h).time z ∧
      (p.cut n h).delivered z ≤ (p.cut (n+1) h).delivered z := by
  have a := p.finite_step (words h (n+1)) n h
    (z.map (p.plan.mask (words h (n+1))).tag)
  rw [p.factor n h (Policy.nested (Nat.le_succ n) h),
    p.factor (n+1) h (Finset.Subset.refl _),Script.time_read,Script.time_read,
    Script.delivered_read,Script.delivered_read]
  exact ⟨Nat.cast_le.mpr a.1,Nat.cast_le.mpr a.2⟩

theorem path_mono (a : Monotone x) : Monotone (p.timeAt x) ∧ Monotone (p.winsAt x) := by
  have g (n : ℕ) : p.timeAt x n ≤ p.timeAt x (n+1) ∧ p.winsAt x n ≤ p.winsAt x (n+1) := by
    obtain ⟨i,⟨t,d⟩,s,b⟩ := ((p.finite_path x a n).and (p.finite_path x a (n+1))).exists
    rw [← t,← d,← s,← b]
    exact p.steps _ _ _
  exact ⟨monotone_nat_of_le_succ (fun i => (g i).1),monotone_nat_of_le_succ (fun i => (g i).2)⟩

#print axioms path_mono
end Stopped
end
end Aloha.Reference
