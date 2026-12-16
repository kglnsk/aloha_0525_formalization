import WingMixed

/-! The three mixed-pair tariffs, with a single ordering of the two
groups fixed before the choice of the inside and outside atoms. -/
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

include s w p f g

theorem neither_wing (h : Time.Pair A.H t u v) (nv : A.loc v ∉ (W.window z).E)
    (a : A.loc v ∉ A.tape.wing t z k l) (d : A.loc v ∉ A.tape.wing t z l k) :
    Multiple A.H t u := by
  have n : A.loc v ∉ A.tape.insideSet t z k ∩ A.tape.insideSet t z l := by
    rw [p.both_inside s.out f.1 g]
    exact fun m => nv (mem_inter.mp m).1
  have e : A.tape.missed t z (A.loc v) = A.tape.groups t z := by
    refine Subset.antisymm (A.tape.groups_sub _ _ _) ?_
    intro r m
    apply Tape.mem_missed.mpr
    refine ⟨m,?_⟩
    rw [g,mem_insert,mem_singleton] at m
    rcases m with rfl|rfl
    · exact fun i => a (mem_sdiff.mpr ⟨i,fun j => n (mem_inter.mpr ⟨i,j⟩)⟩)
    exact fun j => d (mem_sdiff.mpr ⟨j,fun i => n (mem_inter.mpr ⟨i,j⟩)⟩)
  exact (s.missing_multiple w.2.1 h ⟨f.1,by rw [e]; exact f.2.2.1,by rw [e]; exact f.2.2.2⟩).1

omit g in
theorem two_missed (h : Time.Pair A.H t u v) (fr : Fresh A.H t v) (m : Multiple A.H t u) :
    A.slotCost W ≤ Scalar.Y1 A.a (A.span W z) A.n := by
  have j := s.shared_E w.2.1 f.1 p h.left
  have e := s.no_pair w.2.1 f.1 h.left h.right
  rw [mixed_identity w h fr m.notFresh,bill_multiple w m (bill_new w h e),
    s.mixed_transfer w.2.1 h fr m,zero_add,if_pos m,add_zero,Scalar.Y1,span,len_part]
  exact (sub_le_self _ (gross_nonneg _ _ _)).trans
    (add_le_add (insertion_le w z u v) (mixed_multiple h fr m j.1 j.2))

theorem wing_line {i j : K} (e : x = i ::ₘ {j}) (a : i ∈ (W.window z).E)
    (d : j ∉ (W.window z).E) :
    A.slotCost W ≤ if j ∈ A.tape.wing t z k l then
      insideFee A.a (A.span W z) (A.breadth z k l) (A.breadth z l k) (A.breadth z l k) A.n
    else if j ∈ A.tape.wing t z l k then
      insideFee A.a (A.span W z) (A.breadth z k l) (A.breadth z l k) (A.breadth z k l) A.n
    else Scalar.Y1 A.a (A.span W z) A.n := by
  obtain ⟨u,v,h,rfl,rfl⟩ := s.find_pair e
  have fr := (s.pair_fresh w.2.1 p h.flip).mpr a
  split_ifs with b r
  · exact s.wing_mixed w p f g h b fr
  · have m := s.wing_mixed w p f (g.trans (pair_comm k l)) h r fr
    simpa only [insideFee,add_comm (A.breadth z l k) (A.breadth z k l)] using m
  exact s.two_missed w p f h fr (s.neither_wing w p f g h d b r)

#print axioms wing_line
end Parts

end
end Aloha.Frame
