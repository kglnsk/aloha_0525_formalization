import Reroute

/-! Identification at one inverse sample. Flags of the preimage graph
are shared within one sample, so a discount applies simultaneously. -/
namespace Aloha.Time
open Classical
noncomputable section
variable {P : Type} {C : Scene P} {q w z : Ticket P} {a b : P} {t : Nat}

def Same (a b x y : P) := (a = x ∧ b = y) ∨ (a = y ∧ b = x)

structure Sample (q w : Ticket P) : Prop where
  s : q.s = w.s
  d : q.d = w.d
  i : q.i = w.i
  roles : Same q.p q.z w.p w.z

theorem Sample.symm (e : Sample q w) : Sample w q :=
  ⟨e.s.symm,e.d.symm,e.i.symm,by have := e.roles; unfold Same at *; grind⟩

theorem Sample.trans (e : Sample q w) (f : Sample w z) : Sample q z :=
  ⟨e.s.trans f.s,e.d.trans f.d,e.i.trans f.i,by
    have := e.roles
    have := f.roles
    unfold Same at *
    grind⟩

theorem Sample.old (e : Sample q w) (C : Scene P) : Orig C q = Orig C w := by
  unfold Orig
  rw [e.s,e.d]

theorem Sample.vert (e : Sample q w) (C : Scene P) : Vertex C q = Vertex C w := by
  unfold Vertex
  rw [e.s,e.d]

theorem Sample.base (e : Sample q w) (xy : Same q.x q.y w.x w.y) (C : Scene P) :
    B C q = B C w := by
  unfold B
  rw [e.old C,e.s]
  have := e.roles
  unfold Same at *
  funext t
  apply propext
  unfold Base
  grind

/-- A first member identifies the original placement even if the primary
and substituted charges on different tickets have different directions. -/
def Leads (C : Scene P) (q : Ticket P) (a : P) :=
  (a = q.r ∨ a = q.m) ∧ Fresh C.now q.i a

namespace Good

theorem front (g : Good C q) : Leads C q q.r := ⟨.inl rfl,g.split.start.2⟩

theorem leadSplit (g : Good C q) (h : Leads C q a) :
    ∃ b, Split C.now q.s q.i a b ∧ Same a b q.p q.z ∧ (q.d = a ∨ q.d = b) := by
  have := g.roles
  have := g.inside
  rcases h with ⟨e|e,f⟩
  · exact ⟨q.m,e.symm ▸ g.split,by unfold Same; grind,by grind⟩
  · have f' : Fresh C.now q.i q.m := e ▸ f
    exact ⟨q.r,e.symm ▸ g.split.flip f',by unfold Same; grind,by grind⟩

theorem sameSample (g : Good C q) (h : Good C w) (l : Leads C q a)
    (m : Leads C w a) : Sample q w := by
  obtain ⟨b,r,f,x⟩ := g.leadSplit l
  obtain ⟨c,p,e,y⟩ := h.leadSplit m
  obtain ⟨i,u,s⟩ := r.unique p
  have hit := g.hit
  have hit' := h.hit
  have cut := r.cuts.1
  unfold Same at *
  exact ⟨s,by grind,i,by unfold Same; grind⟩

theorem sameFront (g : Good C q) (h : Good C w) (e : q.r = w.r) : Sample q w :=
  g.sameSample h g.front (e.symm ▸ h.front)

theorem sameTarget (g : Good C q) (h : Good C w) (e : Sample q w) (x : q.x = w.x) :
    q.j = w.j ∧ q.v = w.v := by
  have p := g.tgt.start
  rw [e.old C,x] at p
  exact p.unique h.tgt.start

theorem keptRoles (g : Good C q) (e : q.k = q.h) : q.r = q.p ∧ q.m = q.z := by
  have := g.route
  unfold Route at this
  grind

/-- Injectivity before summing weights. All fields are forced by one
sample, the original source and the two ordered outside labels. -/
theorem oneRequest (g : Good C q) (h : Good C w) (e : Sample q w)
    (p : q.p = w.p) (x : q.x = w.x) (y : q.y = w.y) : q = w := by
  obtain ⟨j,v⟩ := g.sameTarget h e x
  have z : q.z = w.z := by have := e.roles; unfold Same at *; grind
  have b := e.base (Or.inl ⟨x,y⟩) C
  have o := e.old C
  have d : D C q = D C w := by unfold D; rw [e.d]
  obtain ⟨_,_,_,s⟩ := g.rule
  obtain ⟨_,_,_,s'⟩ := h.rule
  have l := g.witness
  rw [b,o,p,z] at l
  rw [b,o,p,z,d] at s
  obtain ⟨a,k,_⟩ := Exchange.uniqueDirection l h.witness s s'
  have r : q.r = w.r ∧ q.m = w.m := by
    have := g.route
    have := h.route
    unfold Route at *
    grind
  exact Ticket.ext e.s e.i p z e.d x y j v a k r.1 r.2

theorem opposite (g : Good C q) (h : Good C w) (e : Sample q w)
    (ne : q ≠ w) (x : q.x = w.x) (y : q.y = w.y) :
    q.p = w.z ∧ q.z = w.p := by
  exact e.roles.resolve_left (fun a => ne (g.oneRequest h e a.1 x y))

/-- If the same primary direction on the same triple is used twice, the
prior internal pair and the fact that the source is retained are forced. -/
theorem doublePrimary (g : Good C q) (h : Good C w) (ne : q ≠ w)
    (k : q.k = w.k) (r : q.r = w.r) (x : q.x = w.x) :
    Closed C.now q.k ∧ q.r ≠ q.d := by
  have tr := g.primaryTriple
  rw [k,r,x] at tr
  have y := tr.cycle.cycle.first h.primaryTriple.cycle.cycle
  have e := g.sameFront h r
  have op := g.opposite h e ne x y
  have pn := g.src.start.1.ne
  have dn := g.split.start.1.ne
  by_cases a : q.k = q.h
  · have := g.keptRoles a
    have b : w.k ≠ w.h := by
      intro b
      have := h.keptRoles b
      grind
    have := h.switched b
    have := h.split.start.1.ne
    have := e.d
    exact ⟨k.symm ▸ h.switchClosed b,by grind⟩
  · have := g.switched a
    exact ⟨g.switchClosed a,by grind⟩

theorem markUnswitched (g : Good C q) (r : Redirect C q) : q.k = q.h := by
  obtain ⟨t,m,_⟩ := r
  exact Classical.byContradiction fun e => m.1.opened (g.switchClosed e)

/-- For a fixed target, even on different changed split slots, every
substitution is attached to the same first pair. -/
theorem commonPair (g : Good C q) (h : Good C w) (r : Redirect C q)
    (r' : Redirect C w) (x : q.x = w.x) (f : First C.now t q.x a) :
    q.y = a ∧ w.y = a ∧ Mark C.now q.k t ∧ Mark C.now w.k t := by
  obtain ⟨_,m,p,_⟩ := g.atMark r
  obtain ⟨_,n,u,_⟩ := h.atMark r'
  rw [← x] at u
  obtain ⟨e,y⟩ := p.unique f
  obtain ⟨e',y'⟩ := u.unique f
  exact ⟨y,y',e ▸ m,e' ▸ n⟩

theorem onePerFront (g : Good C q) (h : Good C w) (r : Redirect C q)
    (r' : Redirect C w) (x : q.x = w.x) (a : q.r = w.r) : q = w := by
  obtain ⟨_,_,p,_⟩ := g.atMark r
  obtain ⟨_,y,_,_⟩ := g.commonPair h r r' x p
  have := g.keptRoles (g.markUnswitched r)
  have := h.keptRoles (h.markUnswitched r')
  exact g.oneRequest h (g.sameFront h a) (by grind) x y.symm

theorem onePerMark (g : Good C q) (h : Good C w) (r : Redirect C q)
    (r' : Redirect C w) (x : q.x = w.x) (e : q.k = w.k) : q = w := by
  obtain ⟨_,_,p,_⟩ := g.atMark r
  obtain ⟨_,y,_,_⟩ := g.commonPair h r r' x p
  have tr := g.primaryTriple
  rw [e,x,← y] at tr
  exact g.onePerFront h r r' x (tr.first h.primaryTriple)

theorem twoRedirects (g : Good C q) (h : Good C w) (l : Good C z)
    (r : Redirect C q) (r' : Redirect C w) (r'' : Redirect C z)
    (x : q.x = w.x) (x' : q.x = z.x) : q = w ∨ q = z ∨ w = z := by
  obtain ⟨_,m,p,_⟩ := g.atMark r
  obtain ⟨_,_,_,n⟩ := g.commonPair h r r' x p
  obtain ⟨_,_,_,o⟩ := g.commonPair l r r'' x' p
  rcases m.atMostTwo n o with e|e|e
  · exact .inl (g.onePerMark h r r' x e)
  · exact .inr (.inl (g.onePerMark l r r'' x' e))
  · exact .inr (.inr (h.onePerMark l r' r'' (x.symm.trans x') e))

/-- Primary and redirected charges in the same placement cannot use the
same direction on the same triple. The old target mate witnesses this. -/
theorem noOverlap (g : Good C q) (h : Good C w) (e : Sample q w) (r : Redirect C q)
    (n : ¬Redirect C w) (k : slot C q = slot C w)
    (a : through C q = through C w) (x : q.x = w.x) : False := by
  have tr := g.finalTriple
  rw [k,a,x] at tr
  have eq := tr.cycle.cycle.first h.finalTriple.cycle.cycle
  rw [r.eq.2.2,(unredirected n).2.2] at eq
  exact h.distinct.2.2.2.2.2.2.2 ((g.sameTarget h e x).2.symm.trans eq)
end Good
end
end Aloha.Time
