import PriceBlend

/-! No grid is imposed on the overlap or on the interpolation weight.
The degree itself ranges over the full infinite grid from WitnessGraph. -/
namespace Aloha.Pricing
open Price Matrix
noncomputable section

def prices (n : Profile) (b : Bool) (v : ℝ) : Quote where
  g := if b then n.g1 else n.g0
  G := if b then n.G1 else n.G0
  C := if b then n.C1 else n.C0
  d := if b then n.d1 else n.d0 + n.ad*v
  ds := if b then n.d1 else n.ds + n.ads*v
  c := n.c + n.ac*v
  Gbase := if b then n.G1 else n.G0-n.aG*v

def blend (t : ℝ) (x y : Quote) : Quote where
  g := lerp t x.g y.g
  G := lerp t x.G y.G
  C := lerp t x.C y.C
  d := lerp t x.d y.d
  ds := lerp t x.ds y.ds
  c := lerp t x.c y.c
  Gbase := lerp t x.Gbase y.Gbase

variable {m t v : ℝ} {x y : Quote} {b r : Bool}

theorem grid0 (h : Graph.Grid m) : 0 ≤ m := by
  rcases h with rfl|⟨k,_,rfl⟩ <;> positivity

theorem Conditions.chord (l : Conditions b r m x) (h : Conditions b r m y)
    (mn : 0 ≤ m) (t0 : 0 ≤ t) (t1 : t ≤ 1) : Conditions b r m (blend t x y) := by
  have k : 0 ≤ (j r+m)/2 := by linarith [one_j r]
  have cy : Y b r m (blend t x y) = lerp t (Y b r m x) (Y b r m y) := by
    unfold Y
    split <;> simp only [blend,lerp] <;> ring
  have ca : diag b r m (blend t x y) = lerp t (diag b r m x) (diag b r m y) := by
    unfold diag
    split_ifs <;> simp only [blend,lerp] <;> ring
  constructor
  · rw [cy]
    exact lerp_mono t0 t1 l.y h.y
  · rw [cy,ca,show delta-lerp t (Y b r m x) (Y b r m y) =
      lerp t (delta-Y b r m x) (delta-Y b r m y) by unfold lerp; ring]
    exact l.cone.chord h.cone k t0 t1

theorem Base.chord (l : Base x) (h : Base y) (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    Base (blend t x y) := by
  have c := l.cone.chord h.cone zero_le_one t0 t1
  constructor
  · have l := lerp_mono t0 t1 l.d h.d
    simp only [blend,lerp] at *
    linarith
  · rw [show delta - (blend t x y).d = lerp t (delta-x.d) (delta-y.d) by
        simp only [blend,lerp]; ring]
    exact c

theorem blendSegment (n n' : Profile) (t : ℝ) (b : Bool) (v : ℝ) :
    prices (segment n n' t) b v = blend t (prices n b v) (prices n' b v) := by
  cases b <;> simp [segment,prices,blend,lerp] <;> ring_nf; simp

theorem blendOverlap (n : Profile) (b : Bool) (v : ℝ) :
    prices n b v = blend v (prices n b 0) (prices n b 1) := by
  cases b <;> simp [prices,blend,lerp] <;> ring_nf <;> simp

theorem basePrice {n : Profile} (h : Basic n) (b : Bool) (v0 : 0 ≤ v) (v1 : v ≤ 1) :
    Base (prices n b v) := by
  cases b
  · rw [blendOverlap]
    apply Base.chord _ _ v0 v1
    · simp [prices]
      have d := sub_nonneg.mpr (show n.d0 ≤ delta by linarith [h.d0_le,h.ad_nn])
      exact ⟨by linarith,h.g0_nn,h.G0_nn,by simpa [max_eq_left d] using h.on0⟩
    · simp [prices]
      refine ⟨h.d0_le,h.g0_nn,sub_nonneg.mpr h.aG_le,?_⟩
      rw [max_eq_left (sub_nonneg.mpr h.d0_le),one_mul,← sub_sub]
      exact h.off0
  · simp [prices]
    exact ⟨h.d1_le,h.g1_nn,h.G1_nn,by simpa [max_eq_left (sub_nonneg.mpr h.d1_le)] using h.on1⟩

theorem tailPrice {n : Profile} (h : Basic n) (b r : Bool) (v0 : 0 ≤ v) (v1 : v ≤ 1)
    (m21 : 21 ≤ m) : Conditions b r m (prices n b v) := by
  let p := prices n b v
  have B := basePrice h b v0 v1
  have mn : m ≠ 0 := by linarith
  have sn : 0 ≤ p.ds := by
    cases b
    · exact add_nonneg h.ds_nn (mul_nonneg h.ads_nn v0)
    · exact h.d1_nn
  have a : 0 ≤ p.C+p.G-(if b then Shape.zeta else p.c) := by
    cases b
    · simp only [p,prices,Bool.false_eq_true,if_false]
      linarith [h.c_le,mul_le_of_le_one_right h.ac_nn v1]
    · simp only [p,prices,if_true]
      linarith [h.C1_ge,h.G1_nn]
  obtain ⟨th,l,c⟩ := tail (one_j r) m21 (phi_f r) sn B.d B.cone.gamma a
  have zero : q b r m = 0 := by simp [q,th]
  change Conditions b r m p
  constructor
  · simpa [Y,mn,zero,tilt] using l
  · simpa [diag,Y,mn,zero,tilt,tangentP,← sub_sub] using c

theorem nodeDegrees {n : Numeric.Node} (h : Numeric.valid n = true) (b r : Bool)
    (v0 : 0 ≤ v) (v1 : v ≤ 1) (hm : Graph.Grid m) :
    Conditions b r m (prices (profile n) b v) := by
  have small : ∀ k ∈ Numeric.grid, Conditions b r (k/3 : ℝ) (prices (profile n) b v) := by
    intro k hk
    rw [blendOverlap]
    apply Conditions.chord _ _ (by positivity) v0 v1
    · simpa [prices,profile,quote] using validDegree h hk b false r
    · simpa [prices,profile,quote] using validDegree h hk b true r
  apply gridTruncation (p := fun m => Conditions b r m (prices (profile n) b v)) _ _ _ m hm
  · simpa using small 0 (by simp [Numeric.grid])
  · intro k l u
    apply small
    exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨k-3,List.mem_range.mpr (by omega),by omega⟩))
  · exact fun _ => tailPrice (basic h) b r v0 v1

theorem panelDegrees {n n' : Numeric.Node}
    (h : Numeric.valid n = true) (h' : Numeric.valid n' = true)
    (t0 : 0 ≤ t) (t1 : t ≤ 1) (b r : Bool) (v0 : 0 ≤ v) (v1 : v ≤ 1) (hm : Graph.Grid m) :
    Conditions b r m (prices (segment (profile n) (profile n') t) b v) := by
  rw [blendSegment]
  exact (nodeDegrees h b r v0 v1 hm).chord (nodeDegrees h' b r v0 v1 hm) (grid0 hm) t0 t1

end
end Aloha.Pricing
