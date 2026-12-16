import CoreOld

/-! Recover the prescribed order of two labels, even if the atoms
coincide. A triple meeting E allows the other two labels to be
deleted separately. -/
namespace Aloha.Frame
open Geometry Finset Poisson Time Price Pricing Graph
open scoped Classical
noncomputable section

variable {P K : Type} [Fintype P] {t : ℕ} {A : Frame P K t}


variable {z x : Multiset K} {u v y d e : P} {k l r' : K} {i : ℕ}

namespace Parts
variable (s : A.Parts z x)
include s


theorem find_single (e : x = {k}) : ∃ u, Single A.H t u ∧ A.loc u = k := by
  obtain ⟨u,h⟩ := of_one (s.ar.trans (by simp [e]))
  exact ⟨u,h,Multiset.singleton_inj.mp ((s.single h).symm.trans e)⟩

theorem find_pair (e : x = k ::ₘ {l}) :
    ∃ u v, Time.Pair A.H t u v ∧ A.loc u = k ∧ A.loc v = l := by
  obtain ⟨u,g,rfl⟩ := s.inside_iff.mp (show k ∈ x by simp [e])
  obtain ⟨v,h⟩ := (pair_here g).mp (s.ar.trans (by simp [e]))
  have f := (s.pair h).symm.trans e
  exact ⟨u,v,h,rfl,by simpa only [Multiset.cons_inj_right,Multiset.singleton_inj] using f⟩

theorem find_two (h : x.card = 2) (p : k ∈ x) :
    ∃ u v, Time.Pair A.H t u v ∧ A.loc u = k := by
  obtain ⟨u,g,rfl⟩ := s.inside_iff.mp p
  obtain ⟨v,l⟩ := (pair_here g).mp (s.ar.trans h)
  exact ⟨u,v,l,rfl⟩

theorem find_three (h : x.card = 3) (p : k ∈ x) :
    ∃ u v y, Time.Triple A.H t u v y ∧ A.loc y = k := by
  obtain ⟨a,g,rfl⟩ := s.inside_iff.mp p
  obtain ⟨u,v,y,l⟩ := of_three (s.ar.trans h)
  rcases (l.mem _).mp g with rfl|rfl|rfl
  · exact ⟨_,_,_,l.cycle,rfl⟩
  · exact ⟨_,_,_,l.swap,rfl⟩
  exact ⟨_,_,_,l,rfl⟩

variable [Fintype K] {J I : Type} {W : Reference.Word K J I}

theorem triple_hit (w : A.Valid) (p : A.tape.Catalog t W) (c : A.tape.covered t z)
    (a : meets (W.window z).E x) (h : x.card = 3) : A.slotCost W = initial A.a := by
  obtain ⟨k,d,b⟩ := a
  obtain ⟨_,_,_,g,rfl⟩ := s.find_three h d
  obtain ⟨u,v⟩ := s.meets_fresh w.2.1 p g b
  exact s.triple_discount w c g.cycle.cycle u v

#print axioms find_pair
#print axioms triple_hit
end Parts

end
end Aloha.Frame
