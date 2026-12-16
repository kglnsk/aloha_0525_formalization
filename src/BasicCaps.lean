import CommonLine

/-! No old constraints and the branch with an empty exterior
collision. All estimates now concern the same slice of scored. -/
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

theorem free_cap (u : (W.window z).unrestricted) :
    Window.FreeCap (D.insideWeights t w) (D.sliceScore t wn W z)
      (D.length t w) (D.capAt t w) (D.rowAt t w) := by
  constructor
  · have g : D.AllCost t wn W z 0 (D.rowAt t w).g0 := by
      intro P fin loc A s v
      exact Frame.idle_cost v (s.ar.trans Multiset.card_zero)
    simpa only [Multiset.card_zero,byCount,if_true] using
      o.score (lives_zero _) ((W.window z).idle.mpr u) g
  · intro k l
    have e : D.widthAt t w W z = D.length t w := by
      rw [widthAt,(W.window z).allE u]
      exact o.size_eq
    have f : D.baseAt t w W z = Scalar.g1 (D.length t w) (D.capAt t w) (D.rowAt t w) := by
      simp [baseAt,singleBase,e,Normal.gain]
    rw [← f]
    apply o.singleton (by rw [(W.window z).allE u]; exact mem_univ k) l
    intro P fin loc A s v
    exact s.unrestricted_single v o.catalog u (Multiset.card_singleton k)
  intro x l b
  rw [Scalar.hn,neg_sub]
  apply le_sub_iff_add_le.mpr
  apply o.multiple l ((W.window z).free u _) b
  intro P fin loc A s v
  exact s.unrestricted_many v o.catalog u b

theorem old_cap (u : (W.window z).emptyOld) :
    (W.window z).OldCap (D.insideWeights t w) (D.sliceScore t wn W z)
      (D.length t w) (D.capAt t w) (D.rowAt t w) := by
  refine ⟨?_,?_,fun _ l a g => o.many l a g⟩
  · intro x l a b
    apply le_sub_iff_add_le.mpr
    apply o.multiple l a b.ge
    intro P fin loc A s v
    exact s.old_pair_cost v o.catalog u b
  intro x l a b
  have g : D.AllCost t wn W z x
      (if Poisson.count (W.window z).core x = 3 then upper (D.length t w)
        else if Poisson.count (W.window z).core x = 2 then
          Scalar.F1 (D.rowAt t w) + (Scalar.F1p (D.rowAt t w) - Scalar.F1 (D.rowAt t w)) *
            ind (W.window z).accepts (x.filter (· ∈ (W.window z).core))
        else D.capAt t w) := by
    intro P fin loc A s v
    exact s.old_triple_cost v o.catalog u b
  have e := o.multiple l a (by omega) g
  split_ifs at e ⊢ <;> first | exact le_sub_iff_add_le.mpr e | linarith only [e]

theorem hit_tail (c : D.covered t z) : HitTail (D.insideWeights t w) (W.window z).E
    (D.sliceScore t wn W z) (D.length t w) (D.capAt t w) := by
  intro x l a b
  have g := (W.window z).includes a
  rw [Scalar.hn]
  by_cases q : x.card = 3
  · rw [if_pos q,neg_sub]
    apply le_sub_iff_add_le.mpr
    apply o.multiple l g (by omega)
    intro P fin loc A s v
    exact (s.triple_hit v o.catalog c a q).le
  rw [if_neg q,sub_zero]
  exact o.many l g (by omega)

#print axioms free_cap
#print axioms old_cap
#print axioms hit_tail
end Observation

end
end Aloha.Tape
