import RoleTogether

/-! A charge in the second row has a live origin in both directions.
The queried member has just one earlier partner, still pending and
outside. -/
namespace Aloha.Frame
open Geometry Finset Poisson Time Price Pricing Graph
open scoped Classical
noncomputable section

variable {P K : Type} [Fintype K] [Fintype P] {t : ℕ} {A : Frame P K t}
  {q r : Role P t} {i j : ℕ} {u v y d e : P} {z x : Multiset K}


def Separate (A : Frame P K t) (q : Role P t) :=
  q.a ≠ q.b ∧ A.tape.separate t q.i (A.loc q.a) (A.loc q.b) (A.rest q)

namespace Separate
variable (p : A.Separate q)
include p

theorem hits : A.H t q.a ∧ ¬A.H t q.b :=
  ⟨(mem_inter.mp p.2.2.1).2,(mem_sdiff.mp p.2.2.2).2⟩

theorem root : A.Rooted q :=
  ⟨p.1,p.2.1.2.2.1,A.tape.rect_sub ((A.domain q).sub (mem_inter.mp p.2.2.1).1),
    (mem_sdiff.mp p.2.2.2).1⟩

theorem live (v : A.Valid) : Live A.H t q.i q.a q.b :=
  (v.2.1.active (v.1.mono (Nat.le_succ _)) p.1).mp p.2.active

theorem reverse (v : A.Valid) : Live A.H t q.i q.b q.a := by
  apply (v.2.1.active (v.1.mono (Nat.le_succ _)) p.1.symm).mp
  rw [others_swap]
  exact (p.2.active.reverse (by rw [rest,others_eq _ p.1]; exact v.2.1)).mpr (mem_inter.mp p.2.2.1).1

theorem reversible (v : A.Valid) : Reversible A.H t q.a :=
  ⟨_,_,p.live v,(p.reverse v).start.2⟩

theorem pending (v : A.Valid) : ¬Delivered A.H t q.b := v.2.1.pending_iff.mp p.2.1.2.1

theorem no_reserve (v : A.Valid) : ¬Backed A.H t q.a :=
  fun h => h.no_reverse p.hits.1 (p.reversible v)

theorem ar : arity A.H t = Poisson.count A.B (A.rest q) + 1 := by
  rw [A.role_count p.1,if_pos p.hits.1,if_neg p.hits.2,add_zero]

theorem size : arity A.H t = 1 ∨ arity A.H t = 2 := by
  have : Poisson.count A.B (A.rest q) ≤ 1 := p.2.1.2.2.2
  rw [p.ar]
  omega

theorem unique (m : A.tape.Matches t A.z) (h : A.Separate r) (g : q.a = r.a) : q = r :=
  p.root.unique m h.root g

theorem no_repeat (m : A.tape.Matches t A.z) (b : A.H t d) : ¬Earlier A.H t q.a d := by
  rintro ⟨i,l,a⟩
  exact p.hits.2 ((p.root.only m l a).symm ▸ b)

theorem cost : Role.eval A.loc (fun i => A.tape.secondRow t i A.wn A.n) q =
    (A.data q).charge A.n (decide (arity A.H t = 2)) (A.kind q) := by
  rw [Role.eval,if_pos p.1,Tape.secondRow,if_pos p.2,p.ar]
  simp only [Tape.oneOther,Nat.succ.injEq,rest,data,kind,B,Nat.add_one]

#print axioms reversible
#print axioms cost
end Separate

end
end Aloha.Frame
