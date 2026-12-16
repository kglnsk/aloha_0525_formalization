import InteriorClose

/-! The first member of an extended order need not be active.
Membership of the second member in the smaller set still forces a
unique first pair for the first member. -/
namespace Aloha.Frame
open Geometry Finset Poisson Time Price Pricing Graph
open scoped Classical
noncomputable section

variable {P K : Type} [Fintype K] [Fintype P] {t : ℕ} {A : Frame P K t}
  {q r : Role P t} {i j : ℕ} {u v y d e : P} {z x : Multiset K}


abbrev domain (A : Frame P K t) (q : Role P t) := A.tape.rect t q.i (A.rest q)

structure Rooted (A : Frame P K t) (q : Role P t) : Prop where
  ne : q.a ≠ q.b
  origin : A.tape.origin t q.i (A.rest q)
  broad : A.loc q.a ∈ A.tape.outer t (A.rest q)
  support : A.loc q.b ∈ (A.domain q).S

namespace Rooted
variable (p : A.Rooted q)
include p

theorem pair : Time.Pair A.H q.i q.a q.b := by
  have a : A.H q.i q.a := A.tape.mem_outer.mp p.broad _ p.origin.1 p.origin.2.1
  have b : A.H q.i q.b := p.origin.must p.support
  refine pair_of_two ?_ a b p.ne
  rw [A.role_count p.ne,p.origin.2.1,if_pos a,if_pos b]

theorem earlier : Earlier A.H t q.a q.b := ⟨_,q.i.isLt,p.pair⟩

theorem only (m : A.tape.Matches t A.z) (h : i < t) (g : Time.Pair A.H i q.a d) : q.b = d := by
  have e := g.arity
  rw [A.role_count p.ne,if_pos g.left] at e
  have b : A.H i q.b :=
    A.tape.mem_S.mp p.support _ (m.seen_of_pair h g) (by omega)
  exact ((g.mem q.b).mp b).resolve_left p.ne.symm

theorem first (m : A.tape.Matches t A.z) : First A.H q.i q.a q.b := by
  refine ⟨p.pair,?_⟩
  intro i d h g
  have a := h.trans q.i.isLt
  have b : A.H i q.b := (p.only m a g).symm ▸ g.right
  have e := g.arity
  rw [A.role_count p.ne,if_pos g.left,if_pos b] at e
  exact p.origin.2.2 i h (m.seen_of_pair a g) (by omega)

theorem one (m : A.tape.Matches t A.z) : ¬Multiple A.H t q.a := by
  rintro ⟨_,_,⟨_,a,g⟩,⟨_,b,f⟩,n⟩
  exact n ((p.only m a g).symm.trans (p.only m b f))

theorem unique (m : A.tape.Matches t A.z) (w : A.Rooted r) (e : q.a = r.a) : q = r := by
  have g := w.first m
  rw [← e] at g
  obtain ⟨i,b⟩ := (p.first m).unique g
  exact Role.ext (Fin.ext i) e b

theorem no_outside (m : A.tape.Matches t A.z) (b : A.H t q.b) :
    ¬∃ d, Earlier A.H t q.a d ∧ ¬A.H t d := by
  rintro ⟨d,⟨i,l,g⟩,h⟩
  exact h ((p.only m l g) ▸ b)

theorem no_reserve (m : A.tape.Matches t A.z) (b : A.H t q.b) :
    ¬Backed A.H t q.a := by
  rintro ⟨d,_,e,_,v,_⟩
  exact p.no_outside m b ⟨d,e,v⟩

#print axioms first
#print axioms unique
end Rooted

end
end Aloha.Frame
