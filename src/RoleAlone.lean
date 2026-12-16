import RoleExcluded

/-! A surviving point and its delivered partner have no other old
partners. This property excludes both an active reversible hit and
the reserve restored by a one-point insertion. -/
namespace Aloha.Frame
open Geometry Finset Poisson Time Price Pricing Graph
open scoped Classical
noncomputable section

variable {P K : Type} [Fintype K] [Fintype P] {t : ℕ} {A : Frame P K t}
  {q r : Role P t} {i j : ℕ} {u v y d e : P} {z x : Multiset K}


def Alone (A : Frame P K t) (q : Role P t) :=
  q.a ≠ q.b ∧ A.tape.alone t q.i (A.loc q.a) (A.loc q.b) (A.rest q) ∧
    A.H t q.b ∧ Poisson.count A.B (A.rest q) ≤ 1

abbrev turn (q : Role P t) : Role P t := ⟨q.i,q.b,q.a⟩

namespace Alone
variable (p : A.Alone q)
include p

theorem hits (v : A.Valid) : ¬A.H t q.a ∧ A.H t q.b := ⟨p.2.1.absent v.1,p.2.2.1⟩

theorem root : A.Rooted q :=
  ⟨p.1,p.2.1.1.1,A.tape.rect_sub ((A.domain q).sub p.2.1.1.2.1),
    (Tape.solo_mem.mp p.2.1.2).1⟩

theorem reverse : A.Rooted (turn q) := by
  have g : A.rest (turn q) = A.rest q := others_swap _ _ _
  have f : A.domain (turn q) = A.domain q := by rw [domain,g]
  refine ⟨p.1.symm,?_,?_,?_⟩
  · rw [g]
    exact p.root.origin
  · rw [g]
    exact A.tape.rect_sub ((A.domain q).sub p.root.support)
  rw [f]
  exact p.2.1.1.2.1

theorem earlier : Earlier A.H t q.b q.a := p.root.earlier.flip

theorem delivered (v : A.Valid) : Delivered A.H t q.a :=
  by_contra fun n => p.2.1.1.2.2 (v.2.1.pending_iff.mpr n)

theorem no_reserve (m : A.tape.Matches t A.z) : ¬Backed A.H t q.b := by
  rintro ⟨d,r,⟨j,l,g⟩,⟨i,u,h⟩,_,b⟩
  have e : q.a = d := p.reverse.only m l g
  subst d
  exact b (p.root.only m u h ▸ p.2.2.1)

theorem no_second (v : A.Valid) (w : A.Separate r) (g : q.b = r.a) : False := by
  have e : turn q = r := p.reverse.unique v.2.1 w.root g
  subst r
  exact w.pending v (p.delivered v)

theorem no_repeat (v : A.Valid) (b : A.H t d) : ¬Earlier A.H t q.b d := by
  rintro ⟨_,l,h⟩
  have e : q.a = d := p.reverse.only v.2.1 l h
  exact (p.hits v).1 (e.symm ▸ b)

theorem unique (m : A.tape.Matches t A.z) (h : A.Alone r) (g : q.b = r.b) : q = r := by
  have e : turn q = turn r := p.reverse.unique m h.reverse g
  exact congrArg turn e

theorem ar (v : A.Valid) : arity A.H t = Poisson.count A.B (A.rest q) + 1 := by
  rw [A.role_count p.1,if_pos (p.hits v).2,if_neg (p.hits v).1,add_zero]

theorem size (v : A.Valid) : arity A.H t = 1 ∨ arity A.H t = 2 := by
  have := p.2.2.2
  rw [p.ar v]
  omega

theorem cost (v : A.Valid) {J I : Type} (W : Reference.Word K J I) :
    Role.eval A.loc (fun i => A.tape.soloPaid t i W A.w) q =
      if arity A.H t = 1 then Shape.survivorRate (W.newWidth A.w A.B A.z) else solo := by
  have g : A.tape.alone t q.i (A.loc q.a) (A.loc q.b) (others A.loc q.a q.b) ∧
      A.loc q.b ∈ A.tape.ask t ∧ Poisson.count (A.tape.ask t) (others A.loc q.a q.b) ≤ 1 := p.2
  rw [Role.eval,if_pos p.1,Tape.soloPaid,if_pos g,others_eq _ p.1,p.ar v]
  simp [rest,B,z]

#print axioms no_reserve
#print axioms no_second
#print axioms cost
end Alone

end
end Aloha.Frame
