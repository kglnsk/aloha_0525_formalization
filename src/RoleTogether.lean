import RoleOrigin

/-! The two participants in row one. The extension to the broad set
is used only on a pair. With a third participant the order is live. -/
namespace Aloha.Frame
open Geometry Finset Poisson Time Price Pricing Graph
open scoped Classical
noncomputable section

variable {P K : Type} [Fintype K] [Fintype P] {t : ℕ} {A : Frame P K t}
  {q r : Role P t} {i j : ℕ} {u v y d e : P} {z x : Multiset K}


def Together (A : Frame P K t) (q : Role P t) :=
  q.a ≠ q.b ∧ A.tape.together t q.i (A.loc q.a) (A.loc q.b) (A.rest q)

namespace Together
variable (p : A.Together q)
include p

theorem hits : A.H t q.a ∧ A.H t q.b := by
  refine ⟨?_,(mem_inter.mp p.2.2.2).2⟩
  have g := p.2.2.1
  unfold Band.entrance at g
  split at g
  · exact (mem_inter.mp g).2
  rcases mem_union.mp g with h|h <;> exact (mem_inter.mp h).2

theorem root : A.Rooted q := by
  refine ⟨p.1,p.2.1.2.2.1,?_,(mem_inter.mp p.2.2.2).1⟩
  have g := p.2.2.1
  unfold Band.entrance at g
  split at g
  · exact A.tape.rect_sub (mem_inter.mp g).1
  rcases mem_union.mp g with h|h
  · exact A.tape.rect_sub (mem_inter.mp h).1
  exact (mem_sdiff.mp (mem_inter.mp h).1).1

theorem ar : arity A.H t = Poisson.count A.B (A.rest q) + 2 := by
  rw [A.role_count p.1,if_pos p.hits.1,if_pos p.hits.2]

theorem size : arity A.H t = 2 ∨ arity A.H t = 3 := by
  have : Poisson.count A.B (A.rest q) ≤ 1 := p.2.1.2.2.2
  rw [p.ar]
  omega

theorem closed : Closed A.H t := ⟨_,q.i.isLt,_,_,p.hits.1,p.hits.2,p.root.pair⟩

theorem unpaid (m : A.tape.Matches t A.z) :
    ¬Backed A.H t q.a ∧ ¬∃ d, Earlier A.H t q.a d ∧ ¬A.H t d :=
  ⟨p.root.no_reserve m p.hits.2,p.root.no_outside m p.hits.2⟩

theorem unique (m : A.tape.Matches t A.z) (h : A.Together r) (g : q.a = r.a) : q = r :=
  p.root.unique m h.root g

theorem active (v : A.Valid) (n : arity A.H t = 3) : Live A.H t q.i q.a q.b := by
  have u := p.2.2.1
  have c : Poisson.count A.B (A.rest q) = 1 := by rw [p.ar] at n; omega
  rw [Band.entrance,if_pos (show A.busy q from decide_eq_true c)] at u
  exact (v.2.1.active (v.1.mono (Nat.le_succ _)) p.1).mp
    (p.2.1.start (mem_inter.mp u).1 (mem_inter.mp p.2.2.2).1)

theorem charge : Role.eval A.loc (fun i => A.tape.firstRow t i A.n) q =
    (if arity A.H t = 3 then A.n.C1 + A.n.G1 else A.n.C0 + A.n.G0)/2 := by
  rw [Role.eval,if_pos p.1,Tape.firstRow,if_pos p.2,Tape.oneOther,p.ar]
  simp [rest,B]

#print axioms root
#print axioms active
#print axioms charge
end Together

end
end Aloha.Frame
