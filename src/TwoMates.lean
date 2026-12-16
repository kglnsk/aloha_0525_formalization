import Remainder

/-! The two surviving mates determine exactly two distinct groups in
the reduced multiset. Both deleted members hit their entire groups,
including old queries already met by the background. -/
namespace Aloha.Frame
open Geometry Finset Poisson Time Price Pricing Graph
open scoped Classical
noncomputable section

variable {P K : Type} [Fintype K] [Fintype P] {t : ℕ} {A : Frame P K t}
  {q r : A.Player}

theorem outside_first (q : A.Player) : A.point q ∉ A.B := q.property.1.acts.out.1
theorem outside_second (q : A.Player) : A.owner q ∉ A.B := q.property.1.acts.out.2

theorem leftover_swap (q r : A.Player) : A.leftover q r = A.leftover r q :=
  others_swap _ _ _

namespace apart
variable (e : A.apart q r) (v : A.Valid)
include e v

theorem diff_owner : A.owner q ≠ A.owner r := by
  intro l
  obtain ⟨_,b,_,h⟩ := e.separate v
  have p : Time.Pair A.H (A.org q) (A.src q) (A.mate q) := (q.property.1.live v).start.1
  have a : A.owner q ∈ A.tape.ask (A.org q) := p.right
  rw [l] at a
  exact h ((p.mem _).mp a |>.resolve_left b.symm).symm

theorem covered : A.tape.covered t (A.leftover q r) := by
  intro j u
  obtain ⟨d,h⟩ := (e.remainder v).1 ⟨j,u⟩
  exact (A.residual_pos (q:=A.erased q r)).mpr ⟨d,(A.residual_old q r ⟨j,u⟩ d).mpr h⟩

theorem groups_eq :
    A.tape.groups t (A.leftover q r) = {A.owner q,A.owner r} := by
  obtain ⟨_,b,c,_⟩ := e.separate v
  have g := (e.remainder v).2.1.2
  ext k
  rw [mem_insert,mem_singleton]
  constructor
  · intro l
    obtain ⟨_,h⟩ := Tape.mem_groups.mp l
    obtain ⟨d,a,w,rfl⟩ := (A.rest_mem (q:=A.erased q r)).mp h.1.2.1
    exact ((g d).mp ((owner_group q r a w).mp l)).imp (congrArg A.loc) (congrArg A.loc)
  rintro (rfl|rfl)
  · exact (owner_group q r q.property.1.ne.symm c).mpr ((g _).mpr (.inl rfl))
  exact (owner_group q r b.symm r.property.1.ne.symm).mpr ((g _).mpr (.inr rfl))

theorem leftover_count :
    Poisson.count A.B (A.leftover q r) = arity A.H t := by
  rw [← Tape.count_history,← others_eq A.loc (e.separate v).1,count_one,count_one]
  change _ = _ + (if A.point r ∈ A.B then 1 else 0) + (if A.point q ∈ A.B then 1 else 0)
  rw [if_neg (outside_first q),if_neg (outside_first r),add_zero,add_zero]

theorem ready : A.tape.ready t (A.leftover q r) := by
  refine ⟨e.covered v,(e.leftover_count v).trans_le q.property.1.small,?_,?_⟩
  · rw [e.groups_eq v]
    simp [e.diff_owner v]
  rw [e.groups_eq v]
  intro d h
  rcases mem_insert.mp h with rfl|a
  · exact q.property.1.acts.1.2.1
  obtain rfl := mem_singleton.mp a
  exact r.property.1.acts.1.2.1

theorem point_outside :
    A.point q ∈ A.tape.outsideSet t (A.leftover q r) (A.owner q) := by
  refine Tape.mem_outsideSet.mpr ⟨⟨q.property.1.acts.1.1,outside_first q⟩,?_⟩
  intro j h
  exact (e.remainder v).2.2.1 ⟨j,h.1⟩
    ((sole_iff q.property.1.ne.symm (e.separate v).2.2.1).mp h)

#print axioms groups_eq
#print axioms ready
#print axioms point_outside
end apart
end
end Aloha.Frame
