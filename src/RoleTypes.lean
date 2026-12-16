import RoleCounts

/-! A compulsory success forces every positive role in row three
to be special, with the same unique pending outside partner. -/
namespace Aloha.Frame
open Geometry Finset Poisson Time Price Pricing
open scoped Classical
noncomputable section

variable {P K : Type} [Fintype K] [Fintype P] {t j : ℕ} {A : Frame P K t}
  {q : Role P t} {d y x : P}

def Common (A : Frame P K t) (q : Role P t) (d : P) :=
  d ≠ q.a ∧ d ≠ q.b ∧ ¬Delivered A.H t d ∧ ¬A.H t d ∧
    ∀ j, A.deficit q j → A.H j d

theorem positive.pair_defect (p : A.positive q) (v : A.Valid)
    (s : Single A.H t y) (l : j < t) (e : Time.Pair A.H j y x) : A.deficit q j := by
  have a : y ≠ q.a := fun h => p.acts.out.1 (h ▸ s.hit)
  have b : y ≠ q.b := fun h => p.acts.out.2 (h ▸ s.hit)
  have c : x ≠ q.a := fun h => b ((p.live v).only l (h ▸ e.flip)).symm
  have f : x ≠ q.b := fun h => p.free_mate v s.hit ⟨j,l,h ▸ e.flip⟩
  apply (p.defect v ⟨j,l⟩).mp
  refine ⟨⟨y,x,⟨e.left,a,b⟩,⟨e.right,c,f⟩,e.ne⟩,?_⟩
  rintro ⟨u,z,⟨g,i,_⟩,⟨h,k,_⟩,n⟩
  exact n ((((e.mem u).mp g).resolve_left (fun w => i ((s u).mpr w))).trans
    (((e.mem z).mp h).resolve_left (fun w => k ((s z).mpr w))).symm)

theorem positive.regular (p : A.positive q) (v : A.Valid)
    (h : A.kind q = Exterior.admissible) : ∀ y, A.H t y → Fresh A.H t y := by
  intro y f j x l e
  have s := collision_or_single f (fun w => by have := collision_arity.mp w; have := p.small; omega)
  exact (Tape.category_regular v.1).mp h j (p.pair_defect v s l e)

theorem positive.single (p : A.positive q) (v : A.Valid)
    (h : A.kind q = Exterior.special) : ∃ y, Single A.H t y := by
  obtain ⟨⟨j,g⟩,_⟩ := (Tape.category_special v.1).mp h
  have e := (g.shape p.acts.1.2.2.2).2.2.1
  have q' := count_le (inter_subset_right (s₁:=A.tape.ask j) (s₂:=A.B)) (A.rest q)
  exact of_one (le_antisymm p.small (by rw [p.count]; exact e.symm.trans_le q'))

theorem positive.common (_p : A.positive q) (v : A.Valid)
    (h : A.kind q = Exterior.special) : ∃ d, A.Common q d := by
  obtain ⟨_,u,⟨a,b,c⟩,e⟩ := (Tape.category_special v.1).mp h
  obtain ⟨d,r,g,rfl⟩ := A.rest_mem.mp a
  exact ⟨d,r,g,v.2.1.pending_iff.mp b,c,e⟩

theorem Common.partner (b : A.Common q d) (p : A.positive q) (v : A.Valid)
    (s : Single A.H t y) (e : Earlier A.H t y x) : x = d := by
  obtain ⟨j,l,h⟩ := e
  have g := b.2.2.2.2 j (p.pair_defect v s l h)
  exact (((h.mem _).mp g).resolve_left (fun z => b.2.2.2.1 ((s d).mpr z))).symm

theorem positive.special_price (p : A.positive q) (v : A.Valid)
    (h : A.kind q = Exterior.special) :
    A.value q = billS A.n p.geom / 2 ∧ A.value q ≤ gamma/2 := by
  obtain ⟨_,s⟩ := p.single v h
  have b : A.busy q = true := by rw [p.busy,s.arity]; rfl
  have e : A.value q = billS A.n p.geom / 2 := by
    rw [p.price,b,h]
    rfl
  have g : 0 < A.value q := p
  have a : 0 < billS A.n p.geom := by linarith
  have g1 := (Pricing.separate v.2.2.2.verified.basic v.2.2.2.special _ a).2
  exact ⟨e,by linarith⟩

theorem positive.compulsory (p : A.positive q) (v : A.Valid)
    (s : Single A.H t y) (n : ¬Fresh A.H t y) :
    A.kind q = Exterior.special ∧ ¬Multiple A.H t y ∧
    ∃ d, Earlier A.H t y d ∧ ¬Delivered A.H t d ∧ A.Common q d := by
  have h := (p.category v).resolve_left (fun g => n (p.regular v g _ s.hit))
  obtain ⟨d,u⟩ := p.common v h
  obtain ⟨x,g⟩ := not_fresh n
  obtain rfl := u.partner p v s g
  refine ⟨h,?_,x,g,u.2.2.1,u⟩
  rintro ⟨a,b,r,f,e⟩
  exact e ((u.partner p v s r).trans (u.partner p v s f).symm)

theorem positive.allowed (p : A.positive q) (v : A.Valid)
    (h : A.kind q = Exterior.admissible ∨ ∃ y, A.H t y ∧ ¬Fresh A.H t y) :
    Allowed (Before A.H t) (A.H t) q.a q.b := by
  rcases h with e|⟨y,g,n⟩
  · exact .inl (fun j r => (Tape.category_regular v.1).mp e _ ((p.defect v j).mp r))
  have s := collision_or_single g (fun w => by have := collision_arity.mp w; have := p.small; omega)
  obtain ⟨_,_,d,⟨j,l,f⟩,_,u⟩ := p.compulsory v s n
  exact .inr ⟨y,d,g,⟨f.ne.symm,⟨j,l⟩,f.flip.mem⟩,u.2.2.2.1,
    fun i a => ⟨u.2.2.2.2 i ((p.defect v i).mp a),u.1⟩⟩

#print axioms positive.compulsory
#print axioms positive.allowed
end
end Aloha.Frame
