import TwoMates

/-! Inclusion of the inside and outside position sets, without
replacing the outside denominator by a smaller set that depends on
the other insertion. -/
namespace Aloha.Frame
open Geometry Finset Poisson Time Price Pricing Graph
open scoped Classical
noncomputable section

variable {P K : Type} [Fintype K] [Fintype P] {t : ℕ} {A : Frame P K t}
  {q r : A.Player}

variable {i : A.Old} {k : K}

theorem empty_after (q : A.Player) (i : A.Old) :
    EmptyAfter A.old (A.src q) (A.mate q) i ↔
      Poisson.count (A.tape.ask i.val) (A.rest q) = 0 := by
  rw [← Nat.le_zero,← Nat.not_lt,A.residual_pos]
  exact ⟨fun h ⟨a,u,m,n⟩ => n ((h a u).resolve_left m),
    fun h a u => or_iff_not_imp_left.mpr fun m => by_contra fun n => h ⟨a,u,m,n⟩⟩

theorem single_after (q : A.Player) (i : A.Old) :
    (∃ y, SingleAfter A.old (A.src q) (A.mate q) y i) ↔
      Poisson.count (A.tape.ask i.val) (A.rest q) = 1 := A.residual_one.symm

theorem pivot_after (q : A.Player) (i : A.Old)
    (a : Poisson.count (A.tape.ask i.val) (A.rest q) = 1)
    (b : Poisson.count (A.tape.ask i.val \ A.B) (A.rest q) = 0) :
    ∃ y, A.H t y ∧ SingleAfter A.old (A.src q) (A.mate q) y i := by
  obtain ⟨y,h⟩ := (single_after q i).mpr a
  obtain ⟨p,m,n⟩ := (h y).mpr rfl
  refine ⟨y,?_,h⟩
  by_contra f
  exact (Nat.ne_of_gt ((A.residual_pos (q:=q.val) (S:=A.tape.ask i.val \ A.B)).mpr
    ⟨y,mem_sdiff.mpr ⟨p,f⟩,m,n⟩)) b

abbrev inner (A : Frame P K t) (q r : A.Player) :=
  A.tape.insideSet t (A.leftover q r) (A.owner q)

abbrev outer (A : Frame P K t) (q r : A.Player) :=
  A.tape.outsideSet t (A.leftover q r) (A.owner q)

abbrev box (A : Frame P K t) (q : A.Player) :=
  A.tape.rect t (A.org q) (A.rest q)

namespace apart
variable (e : A.apart q r) (v : A.Valid)
include e v

theorem inner_lower : (A.box q).S ∩ A.B ⊆ A.inner q r := by
  intro k m
  obtain ⟨h,n⟩ := mem_inter.mp m
  refine Tape.mem_inside.mpr ⟨n,?_⟩
  intro j u
  let i : A.Old := ⟨j,u.1.1⟩
  have zx := (e.separate v).2.2.1
  have p := (part_iff (i:=i) q.property.1.ne.symm zx).mp u
  have a := (indexFamilies v.hist (old_vertex v q) (old_vertex v r) zx i).2.1 p
  apply A.tape.mem_S.mp h j i.property
  rcases a with a|a
  · exact ((empty_after q i).mp a).trans_le (Nat.zero_le _)
  exact ((single_after q i).mp a).le

theorem inner_upper : A.inner q r ⊆ A.tape.outer t (A.rest q) ∩ A.B := by
  intro k m
  obtain ⟨h,n⟩ := Tape.mem_inside.mp m
  refine mem_inter.mpr ⟨A.tape.mem_outer.mpr ?_,h⟩
  intro j a b
  let i : A.Old := ⟨j,a⟩
  have zx := (e.separate v).2.2.1
  exact n j ((part_iff (i:=i) q.property.1.ne.symm zx).mpr
    ((indexFamilies v.hist (old_vertex v q) (old_vertex v r) zx i).1
      ((empty_after q i).mpr b)))

theorem outer_upper : A.outer q r ⊆
    ((A.tape.band t (A.org q) (A.rest q)).T ∩ A.tape.U t) ∪
      (((A.box q).E \ A.B) ∩ A.tape.U t) := by
  intro k m
  obtain ⟨⟨u,n⟩,h⟩ := Tape.mem_outsideSet.mp m
  have zx := (e.separate v).2.2.1
  have g : Hits (fun i => Sole A.old (A.H t) (A.src q) (A.src r) i (A.mate q))
      (fun i => k ∈ A.tape.ask i.val) :=
    fun i a => h _ ((sole_iff (i:=i) q.property.1.ne.symm zx).mpr a)
  have f := (envelopes v.hist (old_vertex v q) (old_vertex v r) zx
    (fun i => k ∈ A.tape.ask i.val) (k ∈ (A.box q).R)).2.2 g
  rcases f with ⟨b,a⟩|⟨b,a⟩
  · refine mem_union_left _ (mem_inter.mpr ⟨(A.tape.band_T t _ v.1).mpr
      ⟨b,n,?_⟩,A.tape.memU.mpr u⟩)
    exact fun j l c d => a ⟨j,l⟩ (pivot_after q ⟨j,l⟩ c d)
  refine mem_union_right _ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨?_,n⟩,A.tape.memU.mpr u⟩)
  rw [box,A.tape.rect_E]
  exact mem_sdiff.mpr ⟨A.tape.mem_outer.mpr (fun j l c =>
    b ⟨j,l⟩ ((empty_after q ⟨j,l⟩).mpr c)),a⟩

#print axioms inner_upper
#print axioms outer_upper
end apart
end
end Aloha.Frame
