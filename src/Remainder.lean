import OldSlots

/-! Counts after deleting two first members, expressed in the
unlabelled multiset that is the variable of the Mecke integral. -/
namespace Aloha.Frame
open Geometry Finset Poisson Time Price Pricing Graph
open scoped Classical
noncomputable section

variable {P K : Type} [Fintype K] [Fintype P] {t : ℕ} {A : Frame P K t}
  {q r : A.Player}

variable {i : A.Old} {d : P} {k : K}

abbrev erased (A : Frame P K t) (q r : A.Player) : Role P t := ⟨A.org q,A.src q,A.src r⟩

theorem residual_old (A : Frame P K t) (q r : A.Player) (i : A.Old) (d : P) :
    (A.loc d ∈ A.tape.ask i.val \ A.B ∧ d ≠ A.src q ∧ d ≠ A.src r) ↔
      Remaining A.old (A.H t) (A.src q) (A.src r) i d := by
  rw [mem_sdiff]
  exact ⟨fun ⟨⟨a,b⟩,c,e⟩ => ⟨a,b,c,e⟩,fun ⟨a,b,c,e⟩ => ⟨⟨a,b⟩,c,e⟩⟩

theorem sole_iff (a : d ≠ A.src q) (b : d ≠ A.src r) :
    A.tape.sole t (A.leftover q r) i.val (A.loc d) ↔
      Sole A.old (A.H t) (A.src q) (A.src r) i d := by
  have E := A.residual_one (q:=A.erased q r) (S:=A.tape.ask i.val \ A.B)
  change Poisson.count _ (A.leftover q r) = 1 ↔ ∃ z, ∀ u,
    (A.loc u ∈ A.tape.ask i.val \ A.B ∧ u ≠ A.src q ∧ u ≠ A.src r) ↔ u = z at E
  simp only [A.residual_old] at E
  constructor
  · rintro ⟨_,_,h,n⟩
    obtain ⟨z,g⟩ := E.mp n
    have e := (g d).mp ((A.residual_old _ _ _ _).mp ⟨h,a,b⟩)
    subst z
    exact g
  intro s
  have m := (A.residual_old _ _ _ _).mpr ((s d).mpr rfl)
  exact ⟨i.property,A.rest_mem (q:=A.erased q r) |>.mpr ⟨d,a,b,rfl⟩,m.1,E.mpr ⟨d,s⟩⟩

theorem remaining_miss (q r : A.Player) (i : A.Old) :
    Poisson.count (A.tape.ask i.val ∩ A.B) (A.leftover q r) = 0 ↔
      Miss A.old (A.H t) i := by
  have e := A.residual_pos (q:=A.erased q r) (S:=A.tape.ask i.val ∩ A.B)
  constructor
  · intro n u h m
    have p : u ≠ A.src q := fun g => q.property.1.acts.out.1 (show A.H t (A.src q) from g ▸ m)
    have x : u ≠ A.src r := fun g => r.property.1.acts.out.1 (show A.H t (A.src r) from g ▸ m)
    exact (Nat.ne_of_gt (e.mpr ⟨u,mem_inter.mpr ⟨h,m⟩,p,x⟩)) n
  intro h
  by_contra! p
  obtain ⟨u,g,_⟩ := e.mp (Nat.pos_of_ne_zero p)
  exact h u (mem_inter.mp g).1 (mem_inter.mp g).2

theorem part_iff (a : d ≠ A.src q) (b : d ≠ A.src r) :
    A.tape.shortOf t (A.leftover q r) i.val (A.loc d) ↔
      Part A.old (A.H t) (A.src q) (A.src r) d i := by
  rw [Tape.shortOf,Part,← sole_iff a b,← remaining_miss q r i]
  refine and_congr_right (fun g => ?_)
  rw [count_parts (A.tape.ask i.val) A.B,g.2.2.2]
  omega

theorem owner_group (q r : A.Player) (a : d ≠ A.src q) (b : d ≠ A.src r) :
    A.loc d ∈ A.tape.groups t (A.leftover q r) ↔
      Aloha.Group A.old (A.H t) (A.src q) (A.src r) d := by
  rw [Tape.mem_groups]
  refine ⟨fun ⟨j,h⟩ => ⟨⟨j,h.1.1⟩,(part_iff a b).mp h⟩,?_⟩
  rintro ⟨i,h⟩
  exact ⟨i.val,(part_iff a b).mpr h⟩

theorem clear_old (q : A.Player) : ¬Two (A.H t) :=
  fun h => (Nat.not_le_of_lt (Nat.lt_succ_of_le q.property.1.small)) (collision_arity.mp h)

theorem apart.remainder (e : A.apart q r) (v : A.Valid) :
    (∀ i, ∃ d, Remaining A.old (A.H t) (A.src q) (A.src r) i d) ∧
    (A.mate q ≠ A.mate r ∧ ∀ d, Aloha.Group A.old (A.H t) (A.src q) (A.src r) d ↔
      d = A.mate q ∨ d = A.mate r) ∧
    (∀ i, Sole A.old (A.H t) (A.src q) (A.src r) i (A.mate q) → A.old i (A.src q)) ∧
    (∀ i, Sole A.old (A.H t) (A.src q) (A.src r) i (A.mate r) → A.old i (A.src r)) := by
  obtain ⟨a,b,c,d⟩ := e.separate v
  exact doubleDeletion v.hist (clear_old q) (old_vertex v q) (old_vertex v r)
    (old_allowed v q) (old_allowed v r) a b c d (e.nonedge v)

#print axioms apart.remainder
end
end Aloha.Frame
