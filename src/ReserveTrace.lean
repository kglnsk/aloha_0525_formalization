import Erasure

/-! Necessary conditions left by the two kinds of reserve payment
in the reduced history. In particular a paid member cannot be in a
live reversible order. -/
namespace Aloha.Time
open Finset Poisson Price
open scoped Classical
noncomputable section

variable {P Q : Type} {v : P} {x y d r : Q}
  {H : History P} {G : History Q} {t i k : ℕ}

def Backed (G : History Q) (t : ℕ) (x : Q) :=
  ∃ d r, Earlier G t x d ∧ Earlier G t d r ∧ ¬G t d ∧ ¬G t r

def BackedAt (G : History Q) (t : ℕ) (x : Q) :=
  (∃ y, Pair G t x y) ∧ Backed G t x

def Enhanced (G : History Q) (t : ℕ) (x : Q) :=
  ∃ y, Pair G t x y ∧ (¬Earlier G t x y → ¬Multiple G t x) ∧
    (Fresh G t y → ∃ d r, Earlier G t x d ∧ ¬G t d ∧ d ≠ r ∧
      ∃ i, Closes G i t ∧ Triple G i r x y)

def LastPaid (G : History Q) (t : ℕ) :=
  ∃ x y d, Pair G t x y ∧ Earlier G t x y ∧ Earlier G t x d ∧ ¬G t d

theorem Backed.notFresh (p : Backed G t x) : ¬Fresh G t x := by
  obtain ⟨_,_,e,_⟩ := p
  exact fun f => f.earlier e

theorem Backed.no_reverse (p : Backed G t x) (h : G t x) : ¬Reversible G t x := by
  obtain ⟨d,r,⟨j,l,q⟩,⟨i,u,s⟩,_,n⟩ := p
  rintro ⟨k,z,a,f⟩
  have e := a.only l q
  subst z
  exact n ((a.flip f).only u s ▸ h)

theorem Backed.noD (p : Backed G t x) (h : G t x) : ¬ DD G t := by
  rintro ⟨a,b,q,r,f⟩
  rcases (q.mem _).mp h with rfl|rfl
  · exact p.no_reverse h r
  exact p.notFresh f

theorem LastPaid.repeated (p : LastPaid G t) (h : Pair G t x y) : Earlier G t x y := by
  obtain ⟨_,_,_,q,e,_⟩ := p
  rcases h.same q with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact e
  exact e.flip

theorem Enhanced.one (e : Enhanced G t x) (p : Pair G t x y)
    (n : ¬Earlier G t x y) : ¬Multiple G t x := by
  obtain ⟨b,q,g,_⟩ := e
  obtain rfl := p.unique q
  exact g n

theorem Enhanced.close (e : Enhanced G t x) (p : Pair G t x y) (f : Fresh G t y) :
    ∃ d r, Earlier G t x d ∧ ¬G t d ∧ d ≠ r ∧ ∃ i, Closes G i t ∧ Triple G i r x y := by
  obtain ⟨b,q,_,g⟩ := e
  obtain rfl := p.unique q
  exact g f

theorem Triple.closing (h : Triple G i r x y) (l : i < t) (p : Pair G t x y)
    (f : Fresh G t y) (n : ¬Earlier G t x r) : Closes G i t := by
  refine ⟨⟨_,_,_,h⟩,l,⟨_,_,h.mid,h.right,p⟩,?_⟩
  rintro j jt ⟨a,b,u,w,q⟩
  have a' : a ≠ y := fun e => f jt (e ▸ q)
  have b' : b ≠ y := fun e => f jt (e ▸ q.flip)
  have := (h.mem _).mp u
  have := (h.mem _).mp w
  have := q.ne
  rcases (show (a = x ∧ b = r) ∨ (a = r ∧ b = x) by grind) with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact n ⟨_,jt,q⟩
  exact n ⟨_,jt,q.flip⟩

namespace Erasure
variable (R : Erasure H G v)

theorem trace (o : Offer H k t (R.up x) (R.up y) v (R.up d)) :
    Pair G t x y ∧ Pair G k x d ∧ ¬G t d ∧ BackedAt G t x := by
  have p := R.keep_pair o.first.1
  have w := (R.new_pair o.tr).flip
  have n := mt (R.mem _ _).mpr o.outD
  obtain ⟨b,e,g⟩ := o.partner
  have f : b ≠ v := fun q => o.owner.earlier (q ▸ e.flip)
  obtain ⟨r,rfl⟩ := R.lift b f
  exact ⟨p,w,n,⟨y,p⟩,d,r,⟨k,o.lt,w⟩,R.keep_earlier e,n,mt (R.mem _ _).mpr g⟩

theorem last_trace (o : DClose H k t (R.up x) (R.up y) v) (f : Fresh H t v) :
    LastPaid G t ∧ Pair G k x y := by
  have p := R.keep_pair o.pair
  have q := R.new_pair o.tr.cycle
  obtain ⟨j,b,l,_⟩ := o.rev
  have n : b ≠ v := fun e => f l.lt (e ▸ l.start.1.flip)
  obtain ⟨d,rfl⟩ := R.lift b n
  have w := R.keep_pair l.start.1
  have m : ¬G t d := by
    intro z
    have e := ((p.mem _).mp z).resolve_left w.ne.symm
    subst d
    exact o.free l.lt l.start.1.flip
  exact ⟨⟨x,y,d,p,⟨k,o.cl.lt,q⟩,⟨j,l.lt,w⟩,m⟩,q⟩

end Erasure
#print axioms Erasure.trace
#print axioms Erasure.last_trace
end
end Aloha.Time
