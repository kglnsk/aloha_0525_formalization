import BothCaps

/-! No pointwise estimates are required as inputs. This includes
query regions consisting entirely of atoms with zero weight. -/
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

theorem essential (u : ¬(W.window z).unrestricted) (e : ¬(W.window z).emptyOld) :
    (W.window z).Essential (D.insideWeights t w) (D.sliceScore t wn W z)
      (D.length t w) (D.widthAt t w W z) (D.capAt t w) (D.rowAt t w) := by
  have c := (o.catalog.covered o.out).mp e
  have q : 0 < (D.groups t z).card := card_pos.mpr (nonempty_iff_ne_empty.mpr
    (fun h => u ((o.catalog.unrestricted o.out).mpr ⟨c,h⟩)))
  by_cases a : (D.groups t z).card = 1
  · obtain ⟨d,g⟩ := card_eq_one.mp a
    exact .inl (o.one_cap u c g)
  right
  by_cases f : D.ready t z
  · obtain ⟨⟨d,l⟩,_,g⟩ := f.order
    exact .inr ⟨_,_,o.two_cap f g u⟩
  exact .inl (o.past_cap u c f (by omega))

theorem caps : (W.window z).Caps (D.insideWeights t w) (D.sliceScore t wn W z) (D.rowAt t w) := by
  constructor
  · rw [o.size_eq]
    exact fun h => False.elim (o.pos.ne' h)
  · rw [o.size_eq]
    exact fun _ => o.free_cap
  · rw [o.size_eq]
    exact fun _ => o.old_cap
  rw [o.size_eq]
  exact fun _ => o.essential

#print axioms caps
end Observation

variable [Schedule]

theorem null_idle (c : D.Clean (t+1)) (h : D.length t w = 0)
    (a : Poisson.count (D.ask t) x = 0) (W : Reference.Word K J I) :
    W.stepScore w (D.ask t) x = 0 := by
  have b : size (part w (D.ask t)) = 0 := (size_inside c w).trans h
  have q : Reference.actualWeights.z 0 = 0 := by
    change Real.log (Normal.Z 0 (Schedule.row 0).ell0 (Schedule.row 0).ell1 (Normal.clock 0)) = 0
    rw [Schedule.zero.2.2,Real.log_one]
  rw [Reference.Word.stepScore,b,a,Reference.slot,byCount,if_pos rfl,q,
    show Reference.actualWeights.u 0 = 0 from Schedule.zero.1]
  ring

theorem null_caps (c : D.Clean (t+1)) (h : D.length t w = 0)
    (a : Poisson.count (D.ask t) z = 0) (W : Reference.Word K J I) (wn : 0 ≤ w) :
    (W.window z).Caps (D.insideWeights t w) (D.sliceScore t wn W z) (D.rowAt t w) := by
  constructor
  · intro _ _
    rw [sliceScore,add_zero,scored,null_idle c h a,h,if_neg (lt_irrefl _)]
    norm_num [M]
  all_goals rw [size_inside c,h]; exact fun b => False.elim ((lt_irrefl _) b)

namespace Represents
variable (p : D.Represents t W) (cat : D.Catalog t W)
  (f : W.Fresh (D.ask t)) (wn)
include p cat f

theorem at_window : W.atWindow w (D.ask t) (D.scored t wn W) := by
  intro z a g
  have c := p.clean_next f
  rw [show size (part w (D.ask t)) = D.length t w from size_inside c w]
  rcases (len_nn (part_nn wn (D.U t)) (D.ask t)).eq_or_lt with h|h
  · exact null_caps c h.symm (count_out a) W wn
  exact (show D.Observation t wn W z from ⟨p,cat,f,a,g,h⟩).caps

theorem scored_integral :
    W.integral w (fun x => D.scored t wn W x - W.newPairs w (D.ask t) x) ≤ 0 :=
  W.by_schedule w (D.ask t) wn f (scored_bdd (p.clean_next f) wn W) (p.at_window wn cat f)

#print axioms at_window
#print axioms scored_integral
end Represents

end
end Aloha.Tape
