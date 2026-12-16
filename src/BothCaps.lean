import PastCaps

/-! The two nonintersecting classes are used unchanged for the
mixed pairs, the pairs away from E and all their continuations. -/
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

variable (f : D.ready t z) (g : D.groups t z = {d,e})
include f g

theorem meet_cap :
    MeetCap (D.insideWeights t w) (W.window z).E (D.wing t z d e) (D.wing t z e d)
      (D.sliceScore t wn W z) (D.length t w) (D.widthAt t w W z)
      (D.breadth t w z d e) (D.breadth t w z e d) (D.capAt t w) (D.rowAt t w) := by
  refine ⟨o.hit_tail f.1,?_,?_,?_⟩
  · intro k a b
    rw [sub_eq_add_neg]
    apply o.singleton a b
    intro P fin loc A s v
    obtain ⟨_,h,_⟩ := s.find_single rfl
    exact (s.pending_single v h f).le
  · apply o.pair_limit
    intro k a l b P fin loc A s v
    have q := s.joint_ready v o.catalog f.1 rfl a b f g
    rw [s.wing_rate v o.catalog f g] at q
    exact le_sub_iff_add_le.mpr q
  intro k a h l b i
  apply o.pair a h i
  intro P fin loc A s v
  exact s.wing_line v o.catalog f g rfl a b

omit [Schedule] in
theorem wing_covers (b : both (D.wing t z d e) (D.wing t z e d) x) :
    (W.window z).accepts x := o.catalog.both_allowed o.out f.1 g b

theorem both_cap (u : ¬(W.window z).unrestricted) :
    BothCap (outside (D.insideWeights t w) (· ∈ (W.window z).E))
      (D.wing t z d e) (D.wing t z e d) ((W.window z).net (D.sliceScore t wn W z))
      (D.length t w) (D.widthAt t w W z) (D.breadth t w z d e) (D.breadth t w z e d)
      (D.capAt t w) (D.rowAt t w) := by
  have v {x} (l : lives (outside (D.insideWeights t w) (· ∈ (W.window z).E)) x) :
      ¬meets (W.window z).E x := fun ⟨k,s,y⟩ => outside_avoids l k s y
  constructor
  · intro x l b
    exact (W.window z).net_nonpos (fun a => False.elim (b.not_ge (away_two u a (v l))))
  · intro x l b
    split
    next h =>
      have a := o.wing_covers f g h
      rw [(W.window z).net_eq a]
      apply (add_le_add_iff_right (D.capAt t w)).mp
      apply o.multiple (outside_live l) a b.ge
      intro P fin loc A s w'
      exact sub_le_iff_le_add.mp (s.wing_pair w' o.catalog f g h b)
    next h =>
      apply (W.window z).net_nonpos
      intro a
      apply o.nonpos (outside_live l) a b.ge
      intro P fin loc A s w'
      exact s.off_wing_pair w' o.catalog (v l) f g h b
  · intro x l b
    split
    next h =>
      have a := o.wing_covers f g h
      rw [(W.window z).net_eq a]
      apply le_sub_iff_add_le.mpr
      apply o.multiple (outside_live l) a (by omega)
      intro P fin loc A s w'
      exact s.wing_triple w' o.catalog f g h b
    next _ =>
      apply (W.window z).net_nonpos
      intro a
      apply o.nonpos (outside_live l) a (by omega)
      intro P fin loc A s w'
      exact s.small_triple_cost w' f.1 b f.2.2.1.le
  intro x l b
  split
  next h =>
    have a := o.wing_covers f g h
    rw [(W.window z).net_eq a]
    exact o.many (outside_live l) a b
  next _ =>
    exact (W.window z).net_nonpos (fun a =>
      (o.many (outside_live l) a b).trans (neg_nonpos.mpr o.prices.nonneg))

theorem two_cap (u : ¬(W.window z).unrestricted) :
    (W.window z).TwoCap (D.insideWeights t w) (D.wing t z d e) (D.wing t z e d)
      (D.sliceScore t wn W z) (D.length t w) (D.widthAt t w W z)
      (D.capAt t w) (D.rowAt t w) :=
  ⟨o.catalog.classes _ _ _,o.meet_cap f g,o.both_cap f g u⟩

#print axioms two_cap
end Observation

end
end Aloha.Tape
