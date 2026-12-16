import BasicCaps

/-! A positive excess after taking a supremum still needs a triangle
of missed groups. Its vertices depend only on the unlabelled cloud. -/
namespace Aloha.Tape
open Geometry Finset Poisson Time Price Pricing
open scoped Classical
noncomputable section

variable {K J I : Type} [Fintype K] {D : Tape K} {t : ℕ} {w : K → ℝ}
  {W : Reference.Word K J I} {x z : Multiset K} {d e k l : K}

variable {wn : 0 ≤ w}

namespace Observation
variable (o : D.Observation t wn W z)
include o
variable [Schedule] {r : ℝ}

variable (u : ¬(W.window z).unrestricted) (c : D.covered t z) (n : ¬ D.ready t z)

omit o [Schedule] in
theorem away_two (u : ¬(W.window z).unrestricted) (a : (W.window z).accepts x)
    (b : ¬meets (W.window z).E x) : 2 ≤ x.card := by
  by_contra v
  rcases (show x.card = 0 ∨ x.card = 1 by omega) with g|g
  · have e := Multiset.card_eq_zero.mp g
    exact u ((W.window z).idle.mp (e ▸ a))
  obtain ⟨k,rfl⟩ := Multiset.card_eq_one.mp g
  exact b ⟨k,by simp,(W.window z).memE.mpr a⟩

theorem nonpos (l : lives (D.insideWeights t w) x) (a : (W.window z).accepts x)
    (b : 2 ≤ x.card) (q : D.AllCost t wn W z x (D.capAt t w)) :
    D.sliceScore t wn W z x ≤ 0 := by
  have g := o.multiple l a b q
  exact add_le_iff_nonpos_left.mp g

include u c n

theorem low (l : lives (D.insideWeights t w) x) (a : (W.window z).accepts x)
    (m : ¬meets (W.window z).E x) (b : x.card ≤ 2) : D.sliceScore t wn W z x ≤ 0 := by
  have e := away_two u a m
  apply o.nonpos l a e
  intro P fin loc A s v
  exact s.not_ready_pair v o.catalog m c n (le_antisymm b e)

theorem no_excess (h : (D.groups t z).card ≤ 2) :
    (W.window z).NoExcess (D.insideWeights t w) (D.sliceScore t wn W z) := by
  intro x l m a
  by_cases b : x.card ≤ 2
  · exact o.low u c n l a m b
  by_cases g : x.card = 3
  · apply o.nonpos l a (by omega)
    intro P fin loc A s v
    exact s.small_triple_cost v c g h
  exact (o.many l a (by omega)).trans (neg_nonpos.mpr o.prices.nonneg)

omit n u in
theorem triangle (l : lives (D.insideWeights t w) x) (a : (W.window z).accepts x)
    (g : x.card = 3) (q : 0 < D.sliceScore t wn W z x) :
    Groups.Triangle (imageSet (D.missed t z) x) ∧
      D.sliceScore t wn W z x ≤ beta+3*(D.rowAt t w).G1/2-D.capAt t w := by
  constructor
  · by_contra nh
    apply q.not_ge
    apply o.nonpos l a (by omega)
    intro P fin loc A s v
    exact (s.triple_control v c g).resolve_right (fun k => nh k.2.1)
  have f : D.AllCost t wn W z x (max (D.capAt t w) (beta+3*(D.rowAt t w).G1/2)) := by
    intro P fin loc A s v
    rcases s.triple_control (W:=W) v c g with r|r
    · exact le_max_of_le_left r
    exact le_max_of_le_right r.2.2
  apply le_sub_iff_add_le.mpr
  exact (le_max_iff.mp (o.multiple l a (by omega) f)).resolve_left
    (not_le_of_gt (lt_add_of_pos_left _ q))

theorem triangle_cap :
    (W.window z).TriangleCap (outside (D.insideWeights t w) (· ∈ (W.window z).E))
      (D.missed t z) (D.sliceScore t wn W z) (D.capAt t w) (D.rowAt t w) :=
  ⟨fun _ l a g => o.low u c n (outside_live l) a
    (fun ⟨k,v,q⟩ => outside_avoids l k v q) g,
   fun _ l a g q => o.triangle c (outside_live l) a g q,
   fun _ l a g => o.many (outside_live l) a g⟩

#print axioms no_excess
#print axioms triangle_cap
end Observation

end
end Aloha.Tape
