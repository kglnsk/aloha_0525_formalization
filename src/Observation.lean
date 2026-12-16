import Account

/-! The exterior and public prefix are held fixed. The same scalar
function is used for idle, singleton, pair and higher outcomes. -/
namespace Aloha.Tape
open Geometry Finset Poisson Time Price Pricing
open scoped Classical
noncomputable section

variable {K J I : Type} [Fintype K] {D : Tape K} {t : ℕ} {w : K → ℝ}
  {W : Reference.Word K J I} {x z : Multiset K} {d e k l : K} {n : Profile}


structure Observation (D : Tape K) (t : ℕ) {w : K → ℝ} (_wn : 0 ≤ w)
    (W : Reference.Word K J I) (z : Multiset K) : Prop where
  represents : D.Represents t W
  catalog : D.Catalog t W
  fresh : W.Fresh (D.ask t)
  outer : lives (outside w (· ∈ D.ask t)) z
  locked : W.Locked z
  pos : 0 < D.length t w

variable {wn : 0 ≤ w}

namespace Observation
variable (o : D.Observation t wn W z)
include o

theorem clean : D.Clean (t+1) := o.represents.clean_next o.fresh

theorem out : Poisson.count (D.ask t) z = 0 := count_out o.outer

theorem size_eq : Poisson.size (D.insideWeights t w) = D.length t w := size_inside o.clean w

theorem matched (a : lives (D.insideWeights t w) x) (q : (W.window z).accepts x) :
    D.Matches t (z+x) :=
  o.represents.sound _ ((W.states o.fresh z x (part_mem a)).mpr
    ⟨o.locked,(W.window_open z x).mp q⟩)

variable [Schedule] {r : ℝ}

theorem prices : Scalar.Prices (D.length t w) (D.capAt t w) (D.rowAt t w) :=
  (Schedule.tests _ o.pos).prices

theorem score (l : lives (D.insideWeights t w) x) (a : (W.window z).accepts x)
    (b : D.AllCost t wn W z x r) :
    D.sliceScore t wn W z x ≤
      byCount (Scalar.g0 (D.length t w) (D.capAt t w) (D.rowAt t w))
        (D.baseAt t w W z) (-(D.capAt t w)) x.card + r := by
  have e := W.step_values w (D.ask t) z x o.outer l
  dsimp only at e
  rw [show Poisson.size (part w (D.ask t)) = D.length t w from o.size_eq] at e
  rw [sliceScore,scored,if_pos o.pos,e]
  exact add_le_add le_rfl (finalBill_le (o.matched l a) o.clean o.pos o.out (part_mem l) b)

theorem multiple (l : lives (D.insideWeights t w) x) (a : (W.window z).accepts x)
    (h : 2 ≤ x.card) (b : D.AllCost t wn W z x r) :
    D.sliceScore t wn W z x + D.capAt t w ≤ r := by
  have e := o.score l a b
  rw [byCount,if_neg (by omega : x.card ≠ 0),if_neg (by omega : x.card ≠ 1)] at e
  exact le_sub_iff_add_le.mp (by rwa [sub_eq_neg_add])

theorem singleton (q : k ∈ (W.window z).E) (u : D.insideWeights t w k ≠ 0)
    (b : D.AllCost t wn W z {k} r) :
    D.sliceScore t wn W z {k} ≤ D.baseAt t w W z + r := by
  have a : lives (D.insideWeights t w) {k} := lives_cons (lives_zero _) u
  simpa only [byCount,Multiset.card_singleton,one_ne_zero,if_false,if_true]
    using o.score a ((W.window z).memE.mp q) b

theorem pair (q : k ∈ (W.window z).E) (u : D.insideWeights t w k ≠ 0)
    (v : D.insideWeights t w l ≠ 0)
    (b : D.AllCost t wn W z (k ::ₘ {l}) r) :
    D.sliceScore t wn W z (k ::ₘ {l}) + D.capAt t w ≤ r :=
  o.multiple (lives_cons (lives_cons (lives_zero _) v) u)
    ((W.window z).includes ⟨k,by simp,q⟩) (by simp) b

theorem many (l : lives (D.insideWeights t w) x) (a : (W.window z).accepts x)
    (h : 4 ≤ x.card) : D.sliceScore t wn W z x ≤ -(D.capAt t w) := by
  rw [← zero_sub]
  apply le_sub_iff_add_le.mpr
  apply o.multiple l a (by omega)
  intro P fin loc A s v
  exact (Frame.many_cost v (by rw [s.ar]; exact h)).le

#print axioms score
#print axioms pair
#print axioms many
end Observation

end
end Aloha.Tape
