import WingExtension

/-! The two possible excess regions are disjoint. Away from the
intersection an excess on a pair needs exactly two pending groups,
whereas an excess on a triple needs three distinct groups. -/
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

include s w

theorem triple_control (c : A.tape.covered t z) (r : x.card = 3) :
    A.slotCost W ≤ A.limit ∨
      (3 ≤ (A.tape.groups t z).card ∧ Groups.Triangle (imageSet (A.tape.missed t z) x) ∧
       A.slotCost W ≤ beta + 3*A.n.G1/2) := by
  obtain ⟨_,_,_,h⟩ := of_three (s.ar.trans r)
  apply or_iff_not_imp_left.mpr
  intro n
  have g := s.triple_excess w c h (lt_of_not_ge n)
  exact ⟨Tape.triangle_groups g.1,g⟩

theorem small_triple_cost (c : A.tape.covered t z) (r : x.card = 3)
    (n : (A.tape.groups t z).card ≤ 2) : A.slotCost W ≤ A.limit := by
  obtain ⟨_,_,_,h⟩ := of_three (s.ar.trans r)
  exact s.triple_small w c h n

include p in
theorem pair_control (o : ¬meets (W.window z).E x) (c : A.tape.covered t z)
    (r : x.card = 2) :
    A.slotCost W ≤ A.limit ∨ (A.tape.ready t z ∧ ∀ k l, A.tape.groups t z = {k,l} →
      both (A.tape.wing t z k l) (A.tape.wing t z l k) x) := by
  apply or_iff_not_imp_left.mpr
  intro n
  have f : A.tape.ready t z := by_contra fun a => n (s.not_ready_pair w p o c a r)
  exact ⟨f,fun _ _ g => by_contra fun a => n (s.off_wing_pair w p o f g a r)⟩

#print axioms triple_control
#print axioms pair_control
end Parts

end
end Aloha.Frame
