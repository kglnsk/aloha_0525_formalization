import PriceCriteria

/-! Local weights at actual prices, before summation on the graph. -/
namespace Aloha.Pricing
open Price Matrix Shape
noncomputable section

structure Geometry (a : ℝ) where
  t : ℝ
  u : ℝ
  l : ℝ
  e : ℝ
  R : ℝ
  v : ℝ
  w' : ℝ
  ht : 0 < t
  hu : 0 ≤ u
  hl : 0 ≤ l
  he : 0 ≤ e
  hv : 0 ≤ v
  rt : t ≤ R
  uw : u ≤ w'
  wa : w'+e ≤ a

variable {a m : ℝ} {n : Profile}

def Geometry.w (x : Geometry a) := x.w'+x.e
def Geometry.s (x : Geometry a) := share x.u x.R x.l
def Geometry.coord (x : Geometry a) := x.w/a

theorem Geometry.sn (x : Geometry a) : 0 ≤ x.s := (geometry x.ht x.hu x.hl x.rt).1
theorem Geometry.uwide (x : Geometry a) : x.u ≤ x.w := x.uw.trans (le_add_of_nonneg_right x.he)
theorem Geometry.cn (x : Geometry a) (ap : 0 < a) : 0 ≤ x.coord :=
  div_nonneg (x.hu.trans x.uwide) ap.le
theorem Geometry.cu (x : Geometry a) (ap : 0 < a) : x.coord ≤ 1 := (div_le_one ap).mpr x.wa

def hit0 (a : ℝ) (n : Profile) (w : ℝ) :=
  hit (n.C0+n.G0) (fun u => n.d0 + n.ad*(u/a)) (fun _ => n.C0)
    (fun u => n.ds+n.ads*(u/a)) (fun u => n.c+n.ac*(u/a)) w

def bill (n : Profile) (b : Bool) (x : Geometry a) :=
  if b then rate (busyN x.t x.u x.l x.e x.R x.v x.w' (n.C1+n.G1) n.d1 tauMax) x.t x.R
  else rate (idleN x.t x.u x.l x.e x.w (n.C0+n.G0) (hit0 a n x.w)) x.t x.R

def billS (n : Profile) (x : Geometry a) :=
  rate (specialN x.t x.u x.l x.e x.R x.v x.w' (n.C1+n.G1) n.sigma n.bonus) x.t x.R

def fee (r : Bool) (x : Geometry a) := f r * J * x.s

theorem idleStep (ap : 0 < a) (h : Basic n) (r : Bool) (x : Geometry a)
    (pos : 0 < bill n false x) (m : ℝ) :
    bill n false x - 2*m*fee r x ≤
      2*P false r m (prices n false x.coord)*x.s - diag false r m (prices n false x.coord)*x.s^2 := by
  let d := if m = 0 then n.d0+n.ad*x.coord else n.ds+n.ads*x.coord
  let c := if m = 0 then n.C0 else n.c+n.ac*x.coord
  have cn := x.cn ap
  have cu := x.cu ap
  have dc : eps ≤ d := by
    unfold d
    split
    · exact h.eps0.trans (le_add_of_nonneg_right (mul_nonneg h.ad_nn cn))
    · exact h.epss.trans (le_add_of_nonneg_right (mul_nonneg h.ads_nn cn))
  have cp : 0 ≤ c := by
    unfold c
    split
    · exact h.C0_nn
    · exact add_nonneg h.c_nn (mul_nonneg h.ac_nn cn)
  have cd : c ≤ n.C0+n.G0 := by
    unfold c
    split
    · exact le_add_of_nonneg_right h.G0_nn
    · exact (add_le_add_right (mul_le_of_le_one_right h.ac_nn cu) _).trans h.c_le
  have hitBound : candidate (n.C0+n.G0) d c x.w ≤ hit0 a n x.w := by
    unfold hit0 hit d c
    apply le_trans _ (le_max_right _ _)
    split
    · exact le_max_left _ _
    · exact le_max_right _ _
  have s := idleVertex x.ht x.hu x.hl x.he x.rt x.uwide dc h.room0 cp cd hitBound
    (le_max_left _ _) pos
  have t := subtractDegree (E := m*f r*J) x.sn s
  change bill n false x - 2*(m*f r*J)*x.s ≤
    2*max (delta-d-m*f r*J) 0*x.s - (n.C0+n.G0-c)*x.s^2 at t
  rw [show 2*m*fee r x = 2*(m*f r*J)*x.s by unfold fee; ring]
  by_cases z : m = 0 <;> simpa [d,c,P,Y,q,diag,prices,tilt,z,← sub_sub] using t

theorem angleBounds (r : Bool) (hm : Graph.Grid m) :
    0 ≤ q true r m ∧ q true r m ≤ 19/100 := by
  rcases hm with rfl|⟨k,hk,rfl⟩
  · norm_num [q]
  have z : (1:ℝ) ≤ k/3 := by
    have := (show (3:ℝ) ≤ k by exact_mod_cast hk)
    linarith
  simpa [q,show (k/3:ℝ) ≠ 0 by linarith] using angleRange (one_j r) z

theorem busyStep (h : Basic n) (r : Bool) (x : Geometry a)
    (pos : 0 < bill n true x) (hm : Graph.Grid m) :
    bill n true x - 2*m*fee r x ≤
      2*P true r m (prices n true x.coord)*x.s - diag true r m (prices n true x.coord)*x.s^2 := by
  obtain ⟨z,l⟩ := angleBounds r hm
  obtain ⟨tt,tn⟩ := tiltRange z l
  have an := add_nonneg (add_nonneg (x.ht.le.trans x.rt) x.hl) x.hv
  have tan := tangentAt x.hu an z l
  have s := busyVertex x.ht x.hu x.hl x.he x.rt x.uw x.hv h.eps1 h.room1 tn (tt.trans tn) tan pos
  have t := subtractDegree (E := m*f r*J) x.sn s
  let B := n.C1+n.G1-zeta+zeta*tangentP (q true r m)
  have da : diag true r m (prices n true x.coord) ≤ B := by
    by_cases zero : m = 0
    · simp [diag,prices,B,zero,q,tangentP]
      linarith [h.C1_ge]
    · simp [diag,prices,B,zero]
      linarith
  have pp : P true r m (prices n true x.coord) = max (delta-n.d1+zeta*tilt (q true r m)-m*f r*J) 0 := by
    simp [P,Y,prices]
    congr 1
    ring
  rw [pp, show 2*m*fee r x = 2*(m*f r*J)*x.s by unfold fee; ring]
  exact t.trans (sub_le_sub_left (mul_le_mul_of_nonneg_right da (sq_nonneg x.s)) _)

theorem vertexStep (ap : 0 < a) (h : Basic n) (b r : Bool) (x : Geometry a)
    (pos : 0 < bill n b x) (hm : Graph.Grid m) :
    bill n b x - 2*m*fee r x ≤
      2*P b r m (prices n b x.coord)*x.s - diag b r m (prices n b x.coord)*x.s^2 := by
  cases b
  · exact idleStep ap h r x pos m
  · exact busyStep h r x pos hm

#print axioms vertexStep
end
end Aloha.Pricing
