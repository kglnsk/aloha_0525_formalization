import Requests

/-! Redirection is decided on the changed continuation. -/
namespace Aloha.Time
open Classical
noncomputable section
variable {P : Type} (C : Scene P) (q : Ticket P)

def Redirect := ∃ t, Mark C.now q.k t ∧ Fresh C.now t q.x

def slot := if Redirect C q then q.j else q.k
def through := if Redirect C q then q.d else q.r
def third := if Redirect C q then q.v else q.y

variable {C q} {t u : Nat} {a b : P}

theorem Redirect.eq (h : Redirect C q) :
    slot C q = q.j ∧ through C q = q.d ∧ third C q = q.v :=
  ⟨if_pos h,if_pos h,if_pos h⟩

theorem unredirected (h : ¬Redirect C q) :
    slot C q = q.k ∧ through C q = q.r ∧ third C q = q.y :=
  ⟨if_neg h,if_neg h,if_neg h⟩

namespace Good

theorem atMark (g : Good C q) (r : Redirect C q) :
    ∃ t, Mark C.now q.k t ∧ First C.now t q.x q.y ∧ q.s < t := by
  obtain ⟨t,m,f⟩ := r
  exact ⟨t,m,⟨g.outsideClose m,f⟩,g.safe.before m.1⟩

theorem freshTarget (g : Good C q) (r : Redirect C q) : Fresh C.now q.s q.x := by
  obtain ⟨_,_,p,l⟩ := g.atMark r
  exact p.2.mono (Nat.le_of_lt l)

/-- The target's former origin has to become exactly the fallback triple. -/
theorem fallback (g : Good C q) (r : Redirect C q) :
    Triple C.now q.j q.d q.x q.v := by
  obtain ⟨_,_,_,_,xd,_,vd,_⟩ := g.distinct
  have p := g.tgt.start.1
  have lt := g.tgt.lt
  have same : ∀ w, w ≠ q.d → (C.now q.j w ↔ w = q.x ∨ w = q.v) :=
    fun w e => (g.agree lt e).trans (p.mem w)
  have enters : C.now q.j q.d := by
    apply Classical.byContradiction
    intro n
    exact (g.freshTarget r) lt (show Pair C.now q.j q.x q.v from
      ⟨p.ne,by intro w; have := same w; grind⟩)
  refine ⟨xd.symm,vd.symm,p.ne,?_⟩
  intro w
  have := same w
  grind

/-- A new d,v pair between the target origin and the split would have
cut the old target origin as well. -/
theorem fallbackSafe (g : Good C q) (r : Redirect C q) : SafeTo C.now q.j q.s := by
  have tr := g.fallback r
  refine ⟨g.tgt.lt,?_⟩
  rintro t l u ⟨a,b,ha,hb,p⟩
  have ma := (tr.mem a).mp ha
  have mb := (tr.mem b).mp hb
  have ne := p.ne
  have lt : t < q.s := by
    have := g.missX
    have := g.missV
    have := p.left
    have := p.right
    grind
  have ax : a ≠ q.x := fun e => (g.freshTarget r) lt (e ▸ p)
  have bx : b ≠ q.x := fun e => (g.freshTarget r) lt (e ▸ p.flip)
  have dv : Pair C.now t q.d q.v := by
    rcases (show (a = q.d ∧ b = q.v) ∨ (a = q.v ∧ b = q.d) by grind) with
      ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact p
    · exact p.flip
  exact g.tgt.kept l lt
    (((g.oldPairD lt dv).flip.cuts g.tgt.start.1.ne.symm tr.ab.symm).flip)

theorem finalTriple (g : Good C q) :
    Triple C.now (slot C q) (through C q) q.x (third C q) := by
  by_cases r : Redirect C q
  · rw [r.eq.1,r.eq.2.1,r.eq.2.2]
    exact g.fallback r
  · obtain ⟨k,x,y⟩ := unredirected r
    rw [k,x,y]
    exact g.primaryTriple

theorem finalSafe (g : Good C q) : SafeTo C.now (slot C q) q.s := by
  by_cases r : Redirect C q
  · rw [r.eq.1]
    exact g.fallbackSafe r
  · rw [(unredirected r).1]
    exact g.safe

theorem finalSpent (g : Good C q) : Spent C.now q.s (through C q) := by
  by_cases r : Redirect C q
  · rw [r.eq.2.1]
    exact g.spentD
  · rw [(unredirected r).2.1]
    exact g.split.spent

theorem finalMiss (g : Good C q) :
    ¬ C.now q.s q.x ∧ ¬ C.now q.s (third C q) := by
  refine ⟨g.missX,?_⟩
  by_cases r : Redirect C q
  · rw [r.eq.2.2]
    exact g.missV
  · rw [(unredirected r).2.2]
    exact g.missY

/-- No redirection reaches a closing at two fresh points.
The target would have to pair twice for the first time. -/
theorem laterPair (g : Good C q) (r : Redirect C q) (p : Pair C.now t q.x q.v) :
    ¬Fresh C.now t q.x := by
  obtain ⟨_,_,f,_⟩ := g.atMark r
  exact fun fresh => g.distinct.2.2.2.2.2.2.2 ((First.unique ⟨p,fresh⟩ f).2)

/-- A mark surviving the rule has exactly the orientation claimed for D.
In particular U is excluded. -/
theorem markD (g : Good C q) (m : Mark C.now (slot C q) t) :
    Pair C.now t q.x (third C q) ∧ Reversible C.now t q.x ∧
    ¬Fresh C.now t q.x ∧ Fresh C.now t (third C q) := by
  have p := g.finalTriple.outsiders m.1 (fun _ => m.excludes g.finalSafe g.finalSpent)
  have n : ¬Fresh C.now t q.x := by
    by_cases r : Redirect C q
    · rw [r.eq.2.2] at p
      exact g.laterPair r p
    · rw [(unredirected r).1] at m
      exact fun f => r ⟨t,m,f⟩
  have e := m.eligible p
  exact ⟨p,e.1.resolve_left n,n,e.2.2.resolve_left n⟩

/-- If a substitution reaches a D, it must be backed by an earlier U. -/
theorem backing (g : Good C q) (r : Redirect C q) (m : Mark C.now (slot C q) t) :
    ∃ u, q.j < q.s ∧ q.s < u ∧ u < t ∧ First C.now u q.x q.y ∧
      Fresh C.now u q.y ∧ Mark C.now q.k u ∧ UU C.now u := by
  obtain ⟨u,n,f,l⟩ := g.atMark r
  obtain ⟨w,z,live,fz⟩ := (g.markD m).2.1
  obtain ⟨rfl,rfl⟩ := f.unique live.start
  exact ⟨u,g.tgt.lt,l,live.lt,f,fz,n,q.x,q.y,f.1,f.2,fz⟩

theorem bothFree (g : Good C q) (c : Closes C.now (slot C q) t) (h : UU C.now t) :
    ¬Redirect C q ∧ ¬ Mark C.now (slot C q) t ∧
    Pair C.now t q.x (third C q) := by
  obtain ⟨a,b,p,fa,fb⟩ := h
  have l := g.finalSafe.before c
  have nf := g.finalSpent.notFresh (Nat.le_of_lt l)
  have ex : ∀ d, ¬Pair C.now t (through C q) d := by
    intro d pd
    have := pd.same p
    grind
  have pt := g.finalTriple.outsiders c ex
  have := pt.same p
  have ft : Fresh C.now t q.x := by grind
  refine ⟨?_,fun m => (g.markD m).2.2.1 ft,pt⟩
  intro r
  rw [r.eq.2.2] at pt
  exact g.laterPair r pt ft

end Good
#print axioms Good.safe
#print axioms Good.fallbackSafe
#print axioms Good.markD
#print axioms Good.backing
#print axioms Good.bothFree
end
end Aloha.Time
