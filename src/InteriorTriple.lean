import InteriorPartners

/-! A positive transfer to a triple requires two nonfresh labels.
A prescribed free label can only serve as background. -/
namespace Aloha.Frame
open Geometry Finset Poisson Time Price Pricing Graph
open scoped Classical
noncomputable section

variable {P K : Type} [Fintype K] [Fintype P] {t : ℕ} {A : Frame P K t}
  {q r : A.Player}

variable {z x : Multiset K} {u v y d e : P} {k l r' : K} {i : ℕ}

namespace Parts
variable (s : A.Parts z x)
include s


theorem triple_old (p : Time.Triple A.H t u v y)
    (q : A.tape.crossPair t A.w A.n (A.loc u) (A.loc v) (A.loc y ::ₘ z) ≠ 0) :
    ¬Fresh A.H t u ∧ ¬Fresh A.H t v := by
  obtain ⟨_,r⟩ := Tape.busy_private s.out p.right q
  obtain ⟨_,_,_,g⟩ := s.private_earlier p r
  rw [Tape.crossPair_swap] at q
  obtain ⟨_,w⟩ := Tape.busy_private s.out p.right q
  obtain ⟨_,_,_,f⟩ := s.private_earlier p.cycle.swap w
  exact ⟨fun h => h.earlier g,fun h => h.earlier f⟩

theorem triple_choice (p : Time.Triple A.H t u v y) (f : Fresh A.H t y) :
    A.tape.crossBill t A.w A.n A.z =
      2*A.tape.crossPair t A.w A.n (A.loc u) (A.loc v) (A.loc y ::ₘ z) := by
  have g : A.tape.crossPair t A.w A.n (A.loc u) (A.loc y) (A.loc v ::ₘ z) = 0 :=
    by_contra fun q => (s.triple_old p.swap q).2 f
  have j : A.tape.crossPair t A.w A.n (A.loc v) (A.loc y) (A.loc u ::ₘ z) = 0 :=
    by_contra fun q => (s.triple_old p.cycle q).2 f
  rw [s.triple_full p,Tape.triple_cross s.out p.left p.mid p.right,g,j,mul_zero,add_zero,add_zero]

theorem triple_one (b : Basic A.n) (p : Time.Triple A.H t u v y) (f : Fresh A.H t y) :
    A.tape.crossBill t A.w A.n A.z ≤ A.n.G1/2 :=
  (s.triple_choice p f).trans_le (Tape.busy_le b s.out p.right _ _ _)

theorem triple_two (p : Time.Triple A.H t u v y) (f : Fresh A.H t y) (g : Fresh A.H t v) :
    A.tape.crossBill t A.w A.n A.z = 0 := by
  have j : A.tape.crossPair t A.w A.n (A.loc u) (A.loc v) (A.loc y ::ₘ z) = 0 :=
    by_contra fun q => (s.triple_old p q).2 g
  rw [s.triple_choice p f,j,mul_zero]

theorem triple_all (b : Basic A.n) (p : Time.Triple A.H t u v y)
    (g : A.n.G1 < A.tape.crossBill t A.w A.n A.z) :
    Groups.Triangle (imageSet (A.tape.missed t z) x) := by
  rw [s.triple_full p] at g
  rw [s.triple p]
  exact Tape.all_choices_of_gt b s.out p.left p.mid p.right g

theorem no_cover (h : ¬A.tape.covered t z) : A.tape.crossBill t A.w A.n A.z = 0 := by
  by_cases a : arity A.H t = 2
  · obtain ⟨u,v,p⟩ := of_two a
    have d := mt (fun e : A.tape.ready t z => e.1) h
    have g (y : P) (r : A.H t y) : ¬A.tape.ready t (A.loc y ::ₘ z) :=
      fun w => h ((Tape.covered_add r).mp w.1)
    rw [s.pair_full p,Tape.pair_cross s.out,Tape.blank_pair d,Tape.blank_single (g v p.right),
      Tape.blank_single (g u p.left),mul_zero,add_zero,add_zero]
  by_cases b : arity A.H t = 3
  · obtain ⟨u,v,y,p⟩ := of_three b
    have g (y : P) (r : A.H t y) : ¬A.tape.ready t (A.loc y ::ₘ z) :=
      fun w => h ((Tape.covered_add r).mp w.1)
    rw [s.triple_full p,Tape.triple_cross s.out p.left p.mid p.right,
      Tape.blank_pair (g y p.right),Tape.blank_pair (g v p.mid),Tape.blank_pair (g u p.left)]
    ring
  exact Tape.cross_off (by rwa [Tape.count_history]) (by rwa [Tape.count_history])

#print axioms triple_old
#print axioms triple_all
#print axioms no_cover
end Parts

end
end Aloha.Frame
