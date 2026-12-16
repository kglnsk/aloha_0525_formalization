import TriangleCaps

/-! With at most two groups and no pending pair of groups, the
exterior contribution away from E is nonpositive. Otherwise a third
group gives the extra withdrawal used in the triangle estimate. -/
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

theorem pair_limit
    (g : ∀ k ∈ (W.window z).E, ∀ l ∈ (W.window z).E,
      D.AllCost t wn W z (k ::ₘ {l}) (r-beta)) :
    PairLimit (D.insideWeights t w) (W.window z).E (D.sliceScore t wn W z) (D.capAt t w) r :=
  fun k a s l b d => le_sub_iff_add_le.mp (o.pair a s d (g k a l b))

include u c
theorem one_cap (g : D.groups t z = {d}) :
    (W.window z).OneCap (D.insideWeights t w) (D.sliceScore t wn W z)
      (D.length t w) (D.widthAt t w W z) (D.capAt t w) (D.rowAt t w) := by
  have b : (D.groups t z).card = 1 := by rw [g,card_singleton]
  have h := small_groups b.le
  refine ⟨o.hit_tail c,fun _ => o.one_line c g,?_,o.no_excess u c h (by omega)⟩
  apply o.pair_limit
  intro k a l y P fin loc A s v
  exact le_sub_iff_add_le.mpr (s.joint_one v o.catalog c rfl a y b.ge h)

include n
theorem past_cap (g : 2 ≤ (D.groups t z).card) :
    (W.window z).PastCap (D.insideWeights t w) (D.sliceScore t wn W z)
      (D.length t w) (D.widthAt t w W z) (D.capAt t w) (D.rowAt t w) := by
  refine ⟨o.hit_tail c,fun _ => o.past_line c g n,?_⟩
  by_cases b : (D.groups t z).card ≤ 2
  · left
    refine ⟨?_,o.no_excess u c n b⟩
    apply o.pair_limit
    intro k a l y P fin loc A s v
    have q := (s.joint_several v o.catalog c rfl a y g).1
    rw [blank_pair (D:=A.tape) n,mul_zero,zero_sub] at q
    exact le_sub_iff_add_le.mpr q
  right
  refine ⟨?_,K,inferInstance,D.missed t z,o.triangle_cap u c n⟩
  apply o.pair_limit
  intro k a l y P fin loc A s v
  exact le_sub_iff_add_le.mpr ((s.joint_several v o.catalog c rfl a y g).2 (show 3 ≤ (D.groups t z).card by omega))

#print axioms one_cap
#print axioms past_cap
end Observation

end
end Aloha.Tape
