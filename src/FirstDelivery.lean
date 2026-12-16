import RoleTypes

/-! A special positive term at a free success is assigned to the first
deficient query. In that query the source, delivered packet and common
pending outside packet form an open triple. -/
namespace Aloha.Frame
open Geometry Finset Poisson Time Price Pricing
open scoped Classical
noncomputable section

variable {P K : Type} [Fintype K] [Fintype P] {t j : ℕ} (A : Frame P K t)

def eligible (q : Role P t) :=
  A.kind q = Exterior.admissible ∨ ∃ y, A.H t y ∧ ¬Fresh A.H t y

def vertex (q : Role P t) := A.positive q ∧ A.eligible q
abbrev Player := {q // A.vertex q}

def leftOut (q : Role P t) := A.positive q ∧ ¬A.eligible q

def assigned (q : Role P t) :=
  if e : ∃ j, A.deficit q j then Nat.find e else 0

def grants := univ.filter A.leftOut

variable {A} {q : Role P t} {d y : P}

theorem leftOut.special (h : A.leftOut q) (v : A.Valid) : A.kind q = Exterior.special :=
  (h.1.category v).resolve_left (fun f => h.2 (.inl f))

theorem leftOut.deficit (h : A.leftOut q) (v : A.Valid) :
    A.deficit q (A.assigned q) ∧ ∀ j, A.deficit q j → A.assigned q ≤ j := by
  have e : ∃ j, A.deficit q j := ((Tape.category_special v.1).mp (h.special v)).1
  rw [assigned,dif_pos e]
  exact ⟨Nat.find_spec e,fun _ p => Nat.find_min' e p⟩

theorem leftOut.free (h : A.leftOut q) (v : A.Valid) :
    ∃ y, Single A.H t y ∧ Fresh A.H t y := by
  obtain ⟨x,g⟩ := h.1.single v (h.special v)
  exact ⟨x,g,by_contra (fun n => h.2 (.inr ⟨x,g.hit,n⟩))⟩

theorem leftOut.triple (h : A.leftOut q) (_v : A.Valid) (u : A.deficit q j)
    (s : Single A.H t y) (f : Fresh A.H t y) (b : A.Common q d) :
    Time.Triple A.H j q.a y d ∧ ¬A.H j q.b := by
  obtain ⟨e,_,g,r⟩ := Tape.short.shape u h.1.acts.1.2.2.2
  obtain ⟨x,z,_⟩ := A.residual_pos.mp (show 0 < Poisson.count
    (A.tape.ask j ∩ A.B) (A.rest q) from by rw [g]; decide)
  obtain ⟨xz,xt⟩ := mem_inter.mp z
  have xy : x = y := (s x).mp xt
  subst x
  have hd := b.2.2.2.2 j u
  have a : q.a ≠ y := fun w => h.1.acts.out.1 (w.symm ▸ s.hit)
  have gd : y ≠ d := fun w => b.2.2.2.1 (w ▸ s.hit)
  have o := A.role_count h.1.ne j
  have no : ¬A.H j q.b := r
  rw [e,if_neg no] at o
  have ha : A.H j q.a := by
    by_contra n
    rw [if_neg n] at o
    exact f u.1.1 (pair_of_two o xz hd gd)
  rw [if_pos ha] at o
  exact ⟨triple_of_three o ha xz hd a b.1.symm gd,no⟩

theorem leftOut.delivery (h : A.leftOut q) (v : A.Valid) (u : A.deficit q j)
    (s : Single A.H t y) (f : Fresh A.H t y) (b : A.Common q d) :
    Delivery A.H j t y := by
  obtain ⟨r,n⟩ := h.triple v u s f b
  have l := h.1.live v
  have old : ¬Fresh A.H t q.a := fun w => w l.lt l.start.1
  have z : ¬Delivered A.H t y := v.2.1.pending_iff.mp
    (v.1.queried s.hit (Nat.lt_succ_self _))
  refine ⟨u.1.1,r.mid,s,f,⟨q.a,r.left,old⟩,?_,?_⟩
  · intro x g
    rcases (r.mem x).mp g with rfl|rfl|rfl
    · exact v.2.1.pending_iff.mp h.1.acts.1.1
    · exact z
    exact b.2.2.1
  rintro i g ⟨x,w,a,e,p⟩
  have xx := ((r.mem x).mp a)
  have ww := ((r.mem w).mp e)
  have ap : x ≠ y := fun t' => f g (t' ▸ p)
  have ep : w ≠ y := fun t' => f g (t' ▸ p.flip)
  have := p.ne
  rcases (show x = q.a ∨ w = q.a by grind) with ax|aw
  · subst x
    exact n ((l.only g p).symm ▸ e)
  subst w
  exact n ((l.only g p.flip).symm ▸ a)

theorem leftOut.first_due (h : A.leftOut q) (v : A.Valid) :
    FirstDue A.H (A.assigned q) t ∧ A.H (A.assigned q) q.a := by
  obtain ⟨y,s,f⟩ := h.free v
  obtain ⟨d,b⟩ := h.1.common v (h.special v)
  have u := (h.deficit v).1
  have r := (h.triple v u s f b).1
  exact ⟨⟨⟨_,_,_,r⟩,y,h.delivery v u s f b⟩,r.left⟩

#print axioms leftOut.first_due
end
end Aloha.Frame
