import WingOrder

/-! The two matching charges and the single orientation of the
background transfer give the exact polynomial used by BothCap. -/
namespace Aloha.Frame
open Geometry Finset Poisson Time Price Pricing Graph
open scoped Classical
noncomputable section

variable {P K : Type} [Fintype K] [Fintype P] {t : ℕ} {A : Frame P K t}
  {q r : Role P t} {i j : ℕ} {u v y d e : P} {z x : Multiset K}

variable {J I : Type} {W : Reference.Word K J I}


namespace Parts
variable (s : A.Parts z x) (w : A.Valid) (p : A.tape.Catalog t W)
  {k l : K} (f : A.tape.ready t z) (g : A.tape.groups t z = {k,l})
  (h : Time.Pair A.H t u v) (b : A.loc v ∈ A.tape.wing t z k l)

include s

omit [Fintype K] in
theorem wing_labels (a : both (A.tape.wing t z k l) (A.tape.wing t z l k) x) :
    ∃ u v, A.H t u ∧ A.H t v ∧ u ≠ v ∧ A.loc u ∈ A.tape.wing t z k l ∧
      A.loc v ∈ A.tape.wing t z l k := by
  obtain ⟨⟨_,m,g⟩,⟨_,n,y⟩⟩ := a
  obtain ⟨u,i,rfl⟩ := s.inside_iff.mp m
  obtain ⟨v,j,rfl⟩ := s.inside_iff.mp n
  exact ⟨u,v,i,j,fun e => disjoint_left.mp (Tape.wing_disjoint _ _ _ _ _) g (e.symm ▸ y),g,y⟩

include p w f g

theorem wing_rate : A.tape.rate t A.w A.n z k l =
    chi A.a (A.span W z) (A.breadth z k l) (A.breadth z l k) A.n := by
  rw [p.rate_eq s.out f.1 g,← length_at w]

theorem wing_charge (u : P) (b : A.loc v ∈ A.tape.wing t z k l) :
    A.doubleFee z u v ≤ chi A.a (A.span W z) (A.breadth z k l) (A.breadth z l k) A.n := by
  rw [← s.wing_rate w p f g]
  exact p.one_rate s.out f g (show 0 < len A.w A.B by rw [length_at w]; exact w.2.2.1)
    A.wn w.2.2.2.verified.basic (fun e => mem_compl.mp ((p.classes z k l).1 b) e.2)

theorem wing_pair (a : both (A.tape.wing t z k l) (A.tape.wing t z l k) x)
    (b : x.card = 2) : A.slotCost W - A.limit ≤
      pairExcess A.a (A.span W z) (A.breadth z k l) (A.breadth z l k) A.limit A.n := by
  obtain ⟨u,v,i,j,r,d,e⟩ := s.wing_labels a
  have h := pair_of_two (s.ar.trans b) i j r
  have q := g.trans (pair_comm k l)
  have f1 := s.wing_old w f g h.flip d
  have f2 := s.wing_old w f q h e
  have l1 := s.wing_side (W:=W) w f g h.flip d
  have l2 := s.wing_side (W:=W) w f q h e
  have y := s.wing_charge w p f g v d
  rw [s.width_wing p f q] at l1
  rw [s.width_wing p f g] at l2
  rw [s.two_sides w f.1 h.flip f1.2.1 f2.2.1 f1.1 f2.1,pairExcess,Scalar.Z2]
  rw [chi] at y
  have b : 0 ≤ A.grossAt := gross_nonneg _ _ _
  linarith only [b,l1,l2,y]

#print axioms wing_pair
end Parts

end
end Aloha.Frame
