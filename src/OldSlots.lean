import CrossGroups

/-! Restrict the chronological history to the old collision slots.
This is the index type of the two-deletion argument. -/
namespace Aloha.Frame
open Geometry Finset Poisson Time Price Pricing Graph
open scoped Classical
noncomputable section

variable {P K : Type} [Fintype K] [Fintype P] {t : ℕ} {A : Frame P K t}
  {q r : A.Player}

variable (A)

abbrev Old := {j // A.tape.Seen t j}
def old (i : A.Old) := A.H i.val
abbrev point (q : A.Player) := A.loc (A.src q)
abbrev owner (q : A.Player) := A.loc (A.mate q)
abbrev leftover (q r : A.Player) := others A.loc (A.src q) (A.src r)
def apart (q r : A.Player) := Other A.edges A.org q r

variable {A}

theorem apart.flip (e : A.apart q r) : A.apart r q := by
  refine ⟨e.1.symm,?_⟩
  rintro ⟨n,i,b,c⟩
  exact e.2 ⟨n.symm,i,c,b⟩

theorem apart.ne (e : A.apart q r) : q ≠ r := fun h => e.1 (congrArg A.org h)

theorem apart.separate (e : A.apart q r) (v : A.Valid) :
    A.src q ≠ A.src r ∧ A.src q ≠ A.mate r ∧ A.mate q ≠ A.src r ∧ A.mate q ≠ A.mate r := by
  have a : A.src q ≠ A.src r := fun h => e.ne (source_inj v h)
  have l : Live A.H t (A.org q) (A.src q) (A.mate q) := q.property.1.live v
  have m : Live A.H t (A.org r) (A.src r) (A.mate r) := r.property.1.live v
  have b : A.src r ≠ A.mate q := by
    intro g
    obtain ⟨u,_⟩ := l.overlap m (Or.inr g) (Or.inl rfl)
    exact e.1 (Fin.ext u)
  have k := l.disjoint m a b
  exact ⟨a,k.1.symm,b.symm,k.2.symm⟩

theorem Valid.hist (v : A.Valid) (j : A.Old) : Two (A.old j) :=
  (v.2.1.busy_iff j.property.1).mp j.property.2

theorem Valid.old_pair (v : A.Valid) {x y : P} :
    Aloha.Pair A.old x y ↔ Earlier A.H t x y := by
  refine ⟨fun ⟨n,i,h⟩ => ⟨_,i.property.1,n,h⟩,?_⟩
  rintro ⟨j,l,p⟩
  exact ⟨p.ne,⟨j,v.2.1.seen_of_pair l p⟩,p.mem⟩

theorem old_vertex (v : A.Valid) (q : A.Player) :
    Aloha.Vertex A.old (A.H t) (A.src q) (A.mate q) := by
  have h := q.property.1.vertex v
  have p := q.property.1.live v
  refine ⟨h.outside,h.mateOut,v.old_pair.mpr ⟨_,p.lt,p.start.1⟩,?_,?_⟩
  · intro a e
    obtain ⟨_,l,m⟩ := v.old_pair.mp e
    exact (p.only l m).symm
  exact fun j y => h.tight ⟨j.val,j.property.1⟩ y

theorem old_allowed (v : A.Valid) (q : A.Player) :
    InGraph A.old (A.H t) (A.src q) (A.mate q) := by
  rcases q.property.1.allowed v q.property.2 with h|⟨y,d,b,⟨n,i,g⟩,s,p⟩
  · exact .inl (fun j => h ⟨j.val,j.property.1⟩)
  have z : Earlier A.H t d y := ⟨i.val,i.isLt,n,g⟩
  have e : d ≠ A.src q := by
    intro a
    have r := (old_vertex v q).onlyMate y (a ▸ v.old_pair.mpr z)
    exact (old_vertex v q).mateOut (r ▸ b)
  exact .inr ⟨⟨y,d,b,v.old_pair.mpr z⟩,d,s,e,fun j f => (p ⟨j.val,j.property.1⟩ f).1⟩

theorem apart.nonedge (e : A.apart q r) (v : A.Valid) :
    Nonedge A.old (A.src q) (A.src r) := by
  rintro c ⟨a,b,d,i,h⟩
  have tr : Time.Triple A.H i.val (A.src q) (A.src r) c := ⟨a,b,d,h⟩
  by_cases k : ∃ j, j < t ∧ Internal A.H i.val j
  · obtain ⟨j,l,x,y,hx,hy,p⟩ := k
    have u := (tr.mem _).mp hx
    have w := (tr.mem _).mp hy
    have g := v.old_pair.mpr (show Earlier A.H t x y from ⟨j,l,p⟩)
    have f := v.old_pair.mpr (show Earlier A.H t y x from ⟨j,l,p.flip⟩)
    have := p.ne
    grind
  have z : ∀ j, j < t → ¬ Internal A.H i.val j :=
    fun j a h => k ⟨j,a,h⟩
  obtain ⟨w,u,g,_⟩ := latest_witness (i:=⟨i.val,i.property.1⟩) tr z
  exact False.elim (e.2 ⟨e.ne,w,u,g⟩)

#print axioms apart.nonedge
#print axioms old_allowed
end
end Aloha.Frame
