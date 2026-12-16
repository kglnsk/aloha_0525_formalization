import NormalizerChord
import PanelData
import CertifiedPrices

/-! Interpretation of the mesh at jumps of the clock. The duration
at a knot can only be larger than the one in a neighboring open panel.
The two endpoint certificates use the actual value at that knot. -/
namespace Aloha.Normal
open Real Numeric Aloha.Matrix
noncomputable section

theorem gaps_map : gaps.map (Prod.map Row.n Row.n) = panels := by
  rw [gaps,← List.zip_map,List.map_tail,rowNodes]
  rfl

theorem gapNodes {x y : Row} (p : (x,y) ∈ gaps) : (x.n,y.n) ∈ panels := by
  rw [← gaps_map]
  exact List.mem_map.mpr ⟨(x,y),p,rfl⟩

theorem gapRows {x y : Row} (p : (x,y) ∈ gaps) : x ∈ rows ∧ y ∈ rows :=
  ⟨(List.of_mem_zip p).1,List.mem_of_mem_tail (List.of_mem_zip p).2⟩

theorem coverGap {a : ℝ} (lo : 1/20000 ≤ a) (hi : a ≤ 7) :
    ∃ x y t, (x,y) ∈ gaps ∧ 0 ≤ t ∧ t ≤ 1 ∧ a = lerp t x.n.a y.n.a := by
  obtain ⟨l,r,t,p,t0,t1,eq⟩ := Pricing.cover lo hi
  rw [← gaps_map,List.mem_map] at p
  obtain ⟨⟨x,y⟩,h,q⟩ := p
  cases q
  exact ⟨x,y,t,h,t0,t1,eq⟩

def Cut (l r z : ℝ) := z ≤ l ∨ r ≤ z

structure ClockPanel (l r : ℝ) : Prop where
  on : Cut l r (4/100)
  knot : Cut l r (16/100)
  flat : Cut l r (4/10)
  off : Cut l r (122/100)

variable {l r u a : ℝ}

theorem clockPanel {x y : Row} (p : (x,y) ∈ gaps) : ClockPanel x.n.a y.n.a := by
  have cut := fun {z : ℚ} (hz : z ∈ knots) => Pricing.noSkip (gapNodes p) hz
  constructor
  · simpa [Cut] using cut (z:=4/100) (by decide +kernel)
  · simpa [Cut] using cut (z:=16/100) (by decide +kernel)
  · simpa [Cut] using cut (z:=4/10) (by decide +kernel)
  · simpa [Cut] using cut (z:=122/100) (by decide +kernel)

theorem ClockPanel.maximal (p : ClockPanel l r) (lu : l < u) (ur : u < r)
    (la : l ≤ a) (ar : a ≤ r) : clock u ≤ clock a := by
  have left : ∀ {z}, Cut l r z → z ≤ u → z ≤ a := by
    rintro z (h|h) hz <;> linarith
  have right : ∀ {z}, Cut l r z → u ≤ z → a ≤ z := by
    rintro z (h|h) hz <;> linarith
  rw [clock]
  split
  · rename_i h
    rw [clock,if_pos ⟨left p.flat h.1,right p.off h.2⟩]
  split
  · rename_i h
    have d := left p.knot h.1
    have e := right p.flat h.2.le
    rw [clock]
    split
    · norm_num
    rename_i k
    rw [if_pos ⟨d,lt_of_le_of_ne e (by intro eq; apply k; rw [eq]; norm_num)⟩]
  split
  · rename_i h
    have d := left p.on h.1
    have e := right p.knot h.2.le
    rw [clock]
    split
    · norm_num
    split
    · norm_num
    rename_i k
    rw [if_pos ⟨d,lt_of_le_of_ne e (by intro eq; apply k; rw [eq]; norm_num)⟩]
  · exact clock_nn _

theorem ClockPanel.active (p : ClockPanel l r) (lu : l < u) (ur : u < r) (h : 0 < clock u) :
    4/100 ≤ l ∧ r ≤ 122/100 := by
  have s : 4/100 ≤ u ∧ u ≤ 122/100 := by
    unfold clock at h
    split_ifs at h <;> first | contradiction | constructor <;> linarith
  constructor
  · exact p.on.resolve_right (by linarith)
  · exact p.off.resolve_left (by linarith)

theorem Z_mono {T S a : ℝ} (u v : ℝ) (ap : 0 < a) (ts : T ≤ S) :
    Z a u v T ≤ Z a u v S := by
  have x := mul_pos lam_pos ap
  have p : chance a T ≤ chance a S := by
    apply sub_le_sub_left
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg ts) ap.le)
  exact max_le_max le_rfl (max_le_max le_rfl (add_le_add_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right p x.le) (exp_pos v).le) (denom x).2.le) _))

theorem dutyCast (l r : ℚ) : (duty l r:ℝ) = clock (((l:ℝ)+r)/2) := by
  rw [duty,cast_clock,mid]
  push_cast
  rfl

theorem allowance_cast (l r : ℚ) :
    (r-l:ℝ)^2/(4*(l:ℝ)^2) ≤ (allowance l r:ℝ) := by
  unfold allowance
  split
  · push_cast
    exact le_max_left _ _
  · push_cast
    exact le_rfl

theorem allowance_clk {l r : ℚ} (p : ClockPanel l r) (h : (l:ℝ) < r)
    (active : 0 < (duty l r:ℝ)) :
    ((r:ℝ)-l)^2*Price.lam^2/32 ≤ (allowance l r:ℝ) := by
  rw [dutyCast] at active
  have w := p.active (by linarith) (by linarith) active
  have on : onRange l r = true := by
    apply decide_eq_true
    constructor
    · apply (Rat.cast_le (K:=ℝ)).mp
      simpa using w.1
    · apply (Rat.cast_le (K:=ℝ)).mp
      simpa using w.2
  rw [allowance,if_pos on]
  simp only [Rat.cast_max,Rat.cast_div,Rat.cast_ofNat,Rat.cast_mul,Rat.cast_pow,
    Rat.cast_sub,cast_lam]
  exact le_max_right _ _

end
end Aloha.Normal
