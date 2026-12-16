import Observation

/-! A single line controls all labels and all second atoms. The
choice of that line precedes the integration over either atom. -/
namespace Aloha.Tape
open Geometry Finset Poisson Time Price Pricing
open scoped Classical
noncomputable section

variable {K J I : Type} [Fintype K] {D : Tape K} {t : ℕ} {w : K → ℝ}
  {W : Reference.Word K J I} {x z : Multiset K} {d e k l : K} {n : Profile}

variable {wn : 0 ≤ w}

namespace Observation
variable (o : D.Observation t wn W z)
include o
variable [Schedule] {r : ℝ}

theorem one_line (c : D.covered t z) (g : D.groups t z = {d})
    (q : k ∈ (W.window z).E) (u : D.insideWeights t w k ≠ 0) :
    OneLine (D.insideWeights t w) (W.window z).E (D.sliceScore t wn W z)
      (D.length t w) (D.widthAt t w W z) (D.capAt t w) (D.rowAt t w) k := by
  apply line_choice (D:=D) (t:=t) (d:=d) (z:=z)
  · apply o.singleton q u
    intro P fin loc A s v
    obtain ⟨y,h,rfl⟩ := s.find_single rfl
    exact s.single_one v o.catalog c g h
  intro l n b
  apply o.pair q u b
  intro P fin loc A s v
  obtain ⟨y,a,h,rfl,rfl⟩ := s.find_pair rfl
  exact s.mixed_one v o.catalog c h ((s.pair_fresh v.2.1 o.catalog h.flip).mpr q)
    (mt (s.pair_fresh v.2.1 o.catalog h).mp n) g

theorem past_line (c : D.covered t z) (g : 2 ≤ (D.groups t z).card)
    (e : ¬ D.ready t z) (q : k ∈ (W.window z).E) (u : D.insideWeights t w k ≠ 0) :
    PairLine (D.insideWeights t w) (W.window z).E (D.sliceScore t wn W z) (D.capAt t w) k
      (D.baseAt t w W z + (psi-eta)) (Scalar.Ypast (D.length t w) (D.rowAt t w)) := by
  constructor
  · apply o.singleton q u
    intro P fin loc A s v
    obtain ⟨_,h,_⟩ := s.find_single rfl
    exact s.past_single v g h
  intro l n b
  apply o.pair q u b
  intro P fin loc A s v
  obtain ⟨y,a,h,rfl,rfl⟩ := s.find_pair rfl
  exact s.past_mixed v c h ((s.pair_fresh v.2.1 o.catalog h.flip).mpr q)
    (mt (s.pair_fresh v.2.1 o.catalog h).mp n) e g

#print axioms one_line
#print axioms past_line
end Observation

end
end Aloha.Tape
