import SidePrice

/-! The three scalar ceilings for a pair that misses the intersection. -/
namespace Aloha.Frame
open Geometry Finset Poisson Time Price Pricing Graph
open scoped Classical
noncomputable section

variable {P K : Type} [Fintype K] [Fintype P] {t : ℕ} {A : Frame P K t}
  {q r : Role P t} {i j : ℕ} {u v y d e : P} {z x : Multiset K}

variable {J I : Type} {W : Reference.Word K J I}


namespace Parts
variable (s : A.Parts z x) (w : A.Valid) (c : A.tape.covered t z) (h : Time.Pair A.H t u v)
  (a : ¬Fresh A.H t u) (b : ¬Fresh A.H t v)
  (m : ¬Multiple A.H t u) (n : ¬Multiple A.H t v)
include s w c h

include b in
theorem large_pair (p : Multiple A.H t u) : A.slotCost W ≤ A.limit := by
  rw [s.sides w c h,s.no_double w.2.1 h p,add_zero,
    if_neg (fun r => (h.second.mp r.1).2.1 p),sub_zero]
  apply le_trans (sub_le_self _ (gross_nonneg _ _ _))
  have g := s.side_large (W:=W) w c h p
  by_cases q : Multiple A.H t v
  · have l : A.a*A.n.G1 + 2*lamR ≤ A.limit := w.2.2.2.cap4
    linarith only [l,g,s.side_large (W:=W) w c h.flip q]
  have l : delta+eta + A.a*A.n.G1/2+lamR ≤ A.limit := w.2.2.2.cap5
  linarith only [l,g,(s.side_small (W:=W) w c h.flip b q).1]

include a b m n

theorem two_sides : A.slotCost W = A.sideCost W z u v + A.sideCost W z v u +
    A.doubleFee z u v - psi - A.grossAt := by
  have e := s.no_pair w.2.1 c h.left h.right
  rw [s.sides w c h,if_pos (And.intro (h.second.mpr ⟨a,m,e⟩)
    (h.flip.second.mpr ⟨b,n,fun q => e q.flip⟩))]

theorem discounted (e : A.doubleFee z u v = 0)
    (d : A.splitRole u → A.splitRole v → 2*Price.J ≤ A.grossAt) :
    A.slotCost W ≤ A.limit := by
  rw [s.two_sides w c h a b m n,e,add_zero]
  have l : 2*(delta+eta)-psi-2*Price.J ≤ A.limit := w.2.2.2.cap3
  have g : 0 ≤ A.grossAt := gross_nonneg _ _ _
  obtain ⟨p,q⟩ := s.side_small (W:=W) w c h a m
  obtain ⟨r,o⟩ := s.side_small (W:=W) w c h.flip b n
  by_cases u1 : A.splitRole u
  · by_cases v1 : A.splitRole v
    · linarith only [l,p,r,d u1 v1]
    linarith only [l,p,o v1,g]
  linarith only [l,q u1,r,g]

omit m n in
theorem ordinary_pair (e : A.doubleFee z u v = 0)
    (d : A.splitRole u → A.splitRole v → 2*Price.J ≤ A.grossAt) :
    A.slotCost W ≤ A.limit := by
  by_cases g : Multiple A.H t u
  · exact s.large_pair w c h b g
  by_cases f : Multiple A.H t v
  · exact s.large_pair w c h.flip a f
  exact s.discounted w c h a b g f e d

#print axioms large_pair
#print axioms ordinary_pair
end Parts

end
end Aloha.Frame
