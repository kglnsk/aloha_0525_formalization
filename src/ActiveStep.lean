import BoxSteps

/-! No old order can be created by an additional observation.
An order disappears precisely on a split with at most one other
transmitter in the request. -/
namespace Aloha.Tape
open Geometry Finset Poisson Time
open scoped Classical
noncomputable section

variable {K : Type} [Fintype K] {D : Tape K} {i t : ℕ} {k l : K} {x : Multiset K}

theorem active.rectangles (p : D.active t i k l x) (m : D.Matches t (k ::ₘ l ::ₘ x)) :
    k ∈ (D.rect t i x).R ∧ l ∈ (D.rect t i x).S := by
  have e := D.restore_others t (x:=x) (k:=k) (l:=l)
  have q := (D.prior t x).permitted i k l (D.restOf t x)
  rw [← e] at m
  exact (q.mp ⟨m.holds,p.2.2⟩).2

theorem active.reverse (p : D.active t i k l x) (m : D.Matches t (k ::ₘ l ::ₘ x)) :
    D.active t i l k x ↔ k ∈ (D.rect t i x).S := by
  have e := D.restore_others t (x:=x) (k:=k) (l:=l)
  rw [← e] at m
  rw [active,and_iff_right p.2.1,and_iff_right p.1]
  exact (D.prior t x).reversible m.holds p.2.2

theorem active.past (p : D.active (t+1) i k l x) (u : i < t) : D.active t i k l x := by
  obtain ⟨a,b,c,d,e,f,g,j⟩ := (D.active_iff _ _ _ _ _).mp p
  apply (D.active_iff _ _ _ _ _).mpr
  exact ⟨a.mono (by omega),b.mono (by omega),⟨u,c.2⟩,d,e,f,
    fun r s v => g r s ⟨Nat.lt_succ_of_lt v.1,v.2⟩,
    fun r s v => j r s ⟨Nat.lt_succ_of_lt v.1,v.2⟩⟩

theorem active.continues (p : D.active t i k l x)
    (a : ¬ D.busy t → k ∉ D.ask t) (b : ¬ D.busy t → l ∉ D.ask t)
    (q : D.busy t → Poisson.count (D.ask t) (k ::ₘ l ::ₘ x) = 2 →
      (k ∈ D.ask t ↔ l ∈ D.ask t)) : D.active (t+1) i k l x := by
  obtain ⟨v,w,c,d,e,f,g,j⟩ := (D.active_iff _ _ _ _ _).mp p
  apply (D.active_iff _ _ _ _ _).mpr
  refine ⟨pending.step.mpr ⟨v,a⟩,pending.step.mpr ⟨w,b⟩,⟨Nat.lt_succ_of_lt c.1,c.2⟩,
    d,e,f,fun r h o => g r h ⟨h.trans c.1,o.2⟩,?_⟩
  rintro r h ⟨l',y⟩
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l') with s|rfl
  · exact j r h ⟨s,y⟩
  exact q y

theorem active_next (u : i < t) (m : D.Matches (t+1) (k ::ₘ l ::ₘ x)) :
    D.active (t+1) i k l x ↔ D.active t i k l x ∧
      ((k ∈ D.ask t ↔ l ∈ D.ask t) ∨ 2 ≤ Poisson.count (D.ask t) x) := by
  have e := (Matches.succ.mp m).2
  rw [count_one,count_one] at e
  constructor
  · intro p
    have a := (pending.step.mp p.1).2
    have b := (pending.step.mp p.2.1).2
    have r := ((D.active_iff _ _ _ _ _).mp p).2.2.2.2.2.2.2
    have q := fun h => r t u ⟨Nat.lt_succ_self _,h⟩
    simp only [count_one] at q
    refine ⟨p.past u,?_⟩
    by_cases v : D.busy t
    · specialize q v
      grind
    exact .inl (iff_of_false (a v) (b v))
  rintro ⟨p,g⟩
  refine p.continues ?_ ?_ ?_
  · grind
  · grind
  intro _ y
  rw [count_one,count_one] at y
  grind

#print axioms active_next
end
end Aloha.Tape
