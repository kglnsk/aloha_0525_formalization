import TrackedTime

/-! Agreement of a public word with its chronological query masks.
The accumulator d has no effect on agreement. -/
namespace Aloha.Tape
open Geometry Finset Poisson Reference
open scoped Classical
noncomputable section

variable {K I J : Type} {D : Tape K} {i j t : ℕ} {x : Multiset K}
  {P : Word K J I} {S : Finset K}

theorem Matches.succ :
    D.Matches (t+1) x ↔ D.Matches t x ∧ (D.busy t ↔ 2 ≤ Poisson.count (D.ask t) x) := by
  refine ⟨fun p => ⟨p.mono (by omega),p _ (by omega)⟩,?_⟩
  rintro ⟨p,q⟩ k u
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ u) with a|rfl
  · exact p k a
  exact q

def collisions (D : Tape K) (t : ℕ) (x : Multiset K) :=
  ∀ i, D.Seen t i → 2 ≤ Poisson.count (D.ask i) x

theorem collisions.succ :
    D.collisions (t+1) x ↔ D.collisions t x ∧ (D.busy t → 2 ≤ Poisson.count (D.ask t) x) := by
  refine ⟨fun p => ⟨fun i h => p i ⟨by have := h.1; omega,h.2⟩,fun b => p _ ⟨by omega,b⟩⟩,?_⟩
  rintro ⟨p,q⟩ i ⟨l,b⟩
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with a|rfl
  · exact p i ⟨a,b⟩
  exact q b

variable [Fintype K]

structure Represents (D : Tape K) (t : ℕ) (P : Word K J I) : Prop where
  clean : D.Clean t
  vacant : ∀ S, P.Fresh S ↔ S ⊆ D.U t
  known : ∀ x, P.Open x ↔ D.collisions t x
  sound : ∀ x, P.TrueWord x → D.Matches t x

theorem Represents.start (D : Tape K) : D.Represents 0 (Word.empty K) := by
  refine ⟨fun _ _ _ l => False.elim (by omega),?_,?_,?_⟩
  · simp [Word.Fresh,Word.empty]
  · simp [Word.Open,collisions,Seen]
  simp [Matches]

namespace Represents
variable (p : D.Represents t P)

theorem clean_next (p : D.Represents t P) (h : P.Fresh (D.ask t)) : D.Clean (t+1) := by
  intro i j l u n
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ u) with a|rfl
  · exact p.clean l a n
  exact disjoint_left.mpr fun k hi hj => D.memU.mp ((p.vacant _).mp h hj) _ l n hi

theorem region (p : D.Represents t P) : P.Fresh (D.U t) := (p.vacant _).mpr Subset.rfl

theorem quiet (p : D.Represents t P) (h : P.Fresh (D.ask t)) (n : ¬ D.busy t) (v : ℝ) :
    D.Represents (t+1) (P.quiet (D.ask t) v) := by
  refine ⟨p.clean_next h,fun A => ?_,fun z => ?_,fun z q => ?_⟩
  · rw [D.next_clear n,subset_sdiff,← p.vacant]
    simp only [Word.Fresh,Word.quiet,disjoint_union_right]
    tauto
  · rw [collisions.succ,← p.known]
    simp [Word.Open,Word.quiet,n]
  obtain ⟨r,e⟩ := (P.true_quiet _ _ _).mp q
  exact Matches.succ.mpr ⟨p.sound z r,by simp [e,n]⟩

theorem deliver (p : D.Represents t P) (h : P.Fresh (D.ask t)) (n : ¬ D.busy t) (v : ℝ) :
    D.Represents (t+1) (P.deliver (D.ask t) v) := by
  refine ⟨p.clean_next h,fun A => ?_,fun z => ?_,fun z q => ?_⟩
  · rw [D.next_clear n,subset_sdiff,← p.vacant]
    simp only [Word.Fresh,Word.deliver,Option.forall,Option.elim_none,Option.elim_some]
    tauto
  · rw [collisions.succ,← p.known]
    simp [Word.Open,Word.deliver,n]
  obtain ⟨r,e⟩ := (P.true_delivery _ _ _).mp q
  exact Matches.succ.mpr ⟨p.sound z r,by simp [e,n]⟩

theorem collide (p : D.Represents t P) (h : P.Fresh (D.ask t)) (n : D.busy t) (v : ℝ) :
    D.Represents (t+1) (P.collide (D.ask t) v) := by
  refine ⟨p.clean_next h,fun A => ?_,fun z => ?_,fun z q => ?_⟩
  · rw [D.next_busy n]
    exact p.vacant A
  · rw [collisions.succ,← p.known,P.collision_iff]
    simp [n,and_comm]
  obtain ⟨r,e⟩ := (P.true_collision _ _ _).mp q
  exact Matches.succ.mpr ⟨p.sound z r,iff_of_true n e⟩

theorem opens (p : D.Represents t P) (y x : Multiset K) :
    P.Open (y+x) ↔ (D.journal t y).holds x := by rw [p.known,journal_holds]; rfl

end Represents
#print axioms Represents.collide
end
end Aloha.Tape
