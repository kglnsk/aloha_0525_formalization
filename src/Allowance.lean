import Coincidence
/-!
Use units J/300. A full incidence is 300 or 231, a reduced
incidence 200 or 154. The definition of Reduced below asks for the
particular opposite witness used in the proof. Other discounts can
only decrease the price and need not be taken.
-/
namespace Aloha.Time
open Classical
noncomputable section
variable {P : Type} (C : Scene P) (q : Ticket P)

def Reduced :=
  Vertex C q q.y ∧ Vertex C q q.z ∧
  ∃ h, Exchange.Witness (B C q) (Col (Orig C q) q.z) (Col (Orig C q) q.p) h

def price : Nat :=
  if Fresh (Orig C q) q.i q.z then (if Reduced C q then 200 else 300)
  else (if Reduced C q then 154 else 231)

/-- For a substitution through a first member use the ordinary allowance
unless there is also a substitution whose primary source is d. In that case
assign the extra to the request with r ≠ d. This convention is independent
of the finite subset of requests being estimated. -/
def Extra := Redirect C q ∧ (¬Fresh C.now q.i q.d ∨
  (q.r ≠ q.d ∧ ∃ w, Good C w ∧ Redirect C w ∧ q.x = w.x ∧ q.d = w.r ∧ q.d = w.d))

def Prior (H : History P) (t : Nat) (x y d a : P) :=
  Earlier H t d a ∧ ∃ k, k < t ∧ Triple H k a x y

variable {C q} {w z : Ticket P} {t : Nat} {a b d : P}

theorem fullPrice (C : Scene P) (q : Ticket P) : price C q ≤ 300 := by
  unfold price
  split <;> split <;> decide

theorem reducedPrice (e : Reduced C q) : price C q ≤ 200 := by
  simp only [price,if_pos e]
  split <;> decide

namespace Good
theorem oldPrice (g : Good C q) (f : ¬Fresh C.now q.i q.d) : price C q ≤ 231 := by
  simp only [price,if_neg (g.older f).2.2]
  split <;> decide

theorem discount (_g : Good C q) (h : Good C w) (e : Sample q w)
    (y : Vertex C q q.y) (diff : q.p ≠ w.p) (xy : Same q.x q.y w.x w.y) :
    Reduced C q := by
  obtain ⟨p,z⟩ := e.roles.resolve_left (fun f => diff f.1)
  refine ⟨y,?_,w.h,?_⟩
  · rw [e.vert C,z]
    exact h.vp
  · rw [e.base xy C,e.old C,p,z]
    exact h.witness.1

theorem extraDifferent (g : Good C q) (e : Extra C q) : q.r ≠ q.d := by
  rcases e.2 with old|⟨ne,_⟩
  · exact fun eq => old (eq ▸ g.split.start.2)
  · exact ne

theorem extraOld (g : Good C q) (h : Good C w) (e : Extra C q) (f : Extra C w)
    (x : q.x = w.x) (n : q ≠ w) : ¬Fresh C.now q.i q.d := by
  rcases e.2 with old|⟨ne,z,l,r,xz,dr,dd⟩
  · exact old
  · have nz : z.r ≠ z.d := by
      rcases g.twoRedirects h l e.1 f.1 r x xz with eq|eq|eq
      · exact False.elim (n eq)
      · exact False.elim (ne (by grind))
      · exact eq ▸ h.extraDifferent f
    exact False.elim (nz (dr.symm.trans dd))

/-- If two extras hit the same target, both prices are one-way.
The two prior partners that justify the k bound are distinct. -/
theorem extraPair (g : Good C q) (h : Good C w) (e : Extra C q) (f : Extra C w)
    (x : q.x = w.x) (n : q ≠ w) :
    price C q ≤ 231 ∧ price C w ≤ 231 ∧ q.r ≠ w.r :=
  ⟨g.oldPrice (g.extraOld h e f x n),h.oldPrice (h.extraOld g f e x.symm n.symm),
   fun a => n (g.onePerFront h e.1 f.1 x a)⟩

theorem extraPrior (g : Good C q) (e : Extra C q) (p : First C.now t q.x a) :
    slot C q < t ∧ Prior C.now t q.x a (through C q) q.r := by
  obtain ⟨u,m,f,l⟩ := g.atMark e.1
  obtain ⟨rfl,rfl⟩ := f.unique p
  have dm := g.inside.resolve_left (g.extraDifferent e).symm
  rw [e.1.eq.1,e.1.eq.2.1,dm]
  exact ⟨Nat.lt_trans g.tgt.lt l,⟨q.i,Nat.lt_trans g.split.lt l,g.split.start.1.flip⟩,
    q.k,m.1.lt,g.primaryTriple⟩

theorem ordinaryLead (g : Good C q) (n : ¬Extra C q) : Leads C q (through C q) := by
  by_cases r : Redirect C q
  · rw [r.eq.2.1]
    exact ⟨g.inside,Classical.byContradiction fun nf => n ⟨r,.inl nf⟩⟩
  · rw [(unredirected r).2.1]
    exact g.front

theorem ordinarySplit (g : Good C q) (n : ¬Extra C q) :
    ∃ b, Split C.now q.s q.i (through C q) b ∧ ¬C.now (slot C q) b := by
  obtain ⟨b,h,e,_⟩ := g.leadSplit (g.ordinaryLead n)
  refine ⟨b,h,?_⟩
  intro mem
  have := (g.finalTriple.mem b).mp mem
  have := h.start.1.ne
  have := g.outs
  have := g.vp'
  have := g.vz
  unfold Same at e
  unfold third at *
  split at * <;> grind

/-- Two ordinary charges in one direction, even after redirections, force
a closed triple, and its source is the retained point. -/
theorem ordinaryDouble (g : Good C q) (h : Good C w) (o : ¬ Extra C q) (p : ¬ Extra C w)
    (n : q ≠ w) (k : slot C q = slot C w) (a : through C q = through C w)
    (x : q.x = w.x) :
    Closed C.now (slot C q) ∧ through C q ≠ q.d := by
  have e := g.sameSample h (g.ordinaryLead o) (a.symm ▸ h.ordinaryLead p)
  by_cases r : Redirect C q
  · by_cases s : Redirect C w
    · have dd := e.d
      have nr : q.r ≠ w.r := fun y => n (g.onePerFront h r s x y)
      have := g.inside
      have := h.inside
      have := g.roles
      have := h.roles
      have := e.roles
      unfold Same at *
      rcases (show q.r = q.d ∨ w.r = w.d by grind) with eq|eq
      · exact False.elim (p ⟨s,.inr ⟨by grind,q,g,r,x.symm,by grind,dd.symm⟩⟩)
      · exact False.elim (o ⟨r,.inr ⟨by grind,w,h,s,x,by grind,dd⟩⟩)
    · exact False.elim (g.noOverlap h e r s k a x)
  · by_cases s : Redirect C w
    · exact False.elim (h.noOverlap g e.symm s r k.symm a.symm x.symm)
    · rw [(unredirected r).1,(unredirected s).1] at k
      rw [(unredirected r).2.1,(unredirected s).2.1] at a
      rw [(unredirected r).1,(unredirected r).2.1]
      exact g.doublePrimary h n k a x

/-- Any earlier internal pair must avoid the source of an ordinary charge. -/
theorem sourceExcluded (g : Good C q) (o : ¬ Extra C q) (l : t < slot C q)
    (p : Pair C.now t a b) (ha : C.now (slot C q) a) (hb : C.now (slot C q) b) :
    through C q ≠ a ∧ through C q ≠ b := by
  obtain ⟨d,h,n⟩ := g.ordinarySplit o
  have lt := Nat.lt_trans l g.finalSafe.1
  exact ⟨fun e => n ((h.only lt (e.symm ▸ p)) ▸ hb),
         fun e => n ((h.only lt (e.symm ▸ p.flip)) ▸ ha)⟩

theorem targetFresh (g : Good C q) (e : Extra C q) :
    Fresh C.now (slot C q) q.x := (g.freshTarget e.1).mono (Nat.le_of_lt g.finalSafe.1)

/-- An extra always witnesses a strict temporal order of two members. -/
theorem extraOrder (g : Good C q) (e : Extra C q) :
    ∃ s, ¬Fresh C.now s (through C q) ∧ Fresh C.now s q.x :=
  ⟨q.s,g.finalSpent.notFresh (Nat.le_refl _),g.freshTarget e.1⟩

end Good
#print axioms Good.twoRedirects
#print axioms Good.extraPair
#print axioms Good.extraPrior
#print axioms Good.ordinaryDouble
#print axioms Good.sourceExcluded
end
end Aloha.Time
