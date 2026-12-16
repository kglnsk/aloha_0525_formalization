import Shape
/-! Pair value, clipping, and both upper bounds on its integrated drop.
The last argument of Δ is zero for a repeat and T+v for a triple. -/
namespace Aloha.Shape
open Price
noncomputable section

def zeta : ℝ := delta-eps
def raw (r l : ℝ) := eps*r^2 + zeta*Q r l
def F (r l : ℝ) := raw (min r cap) l
def value (r R l : ℝ) := F r l / (2*r*R)
def drop (t u l e b : ℝ) := F (t+u) (l+e) - F t l - F u (e+b)

theorem ep : 0 < eps := by norm_num [eps]
theorem zp : 0 < zeta := by norm_num [zeta,delta,eps]
theorem dp : 0 < delta := by norm_num [delta]
theorem cp : 0 < cap := by norm_num [cap]
theorem ez : eps + zeta = delta := by unfold zeta; ring

variable {r R t u l e b a : ℝ}

theorem rawNonneg (hr : 0 ≤ r) (hl : 0 ≤ l) : 0 ≤ raw r l :=
  add_nonneg (mul_nonneg ep.le (sq_nonneg _)) (mul_nonneg zp.le (qNonneg hr hl))

theorem rawMono (hr : 0 ≤ r) (le : r ≤ R) (hl : 0 ≤ l) : raw r l ≤ raw R l := by
  obtain ⟨d,hd,rfl⟩ := exists_nonneg_add_of_le le
  exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr le 2) ep.le)
    (mul_le_mul_of_nonneg_left (qMono hr hd hl) zp.le)

theorem rawBound (hr : 0 ≤ r) (hl : 0 ≤ l) : raw r l ≤ delta*r^2 := by
  have := mul_le_mul_of_nonneg_left (qSquare hr hl) zp.le
  unfold raw
  rw [← ez]
  linarith

theorem clip (hr : 0 ≤ r) (hl : 0 ≤ l) : F r l ≤ raw r l :=
  rawMono (le_min hr cp.le) (min_le_left _ _) hl

theorem f0 (r : ℝ) : F r 0 = delta * (min r cap)^2 := by
  rw [F,raw,zero_right,← add_mul,ez]

theorem fNonneg (hr : 0 ≤ r) (hl : 0 ≤ l) : 0 ≤ F r l :=
  rawNonneg (le_min hr cp.le) hl

theorem valueRange (hr : 0 ≤ r) (hrR : r ≤ R) (hl : 0 ≤ l) :
    0 ≤ value r R l ∧ value r R l ≤ delta/2 := by
  have nn := fNonneg hr hl
  have r0 := hr.trans hrR
  unfold value
  refine ⟨by positivity,?_⟩
  rcases hr.eq_or_lt with z|p
  · rw [← z,mul_zero,zero_mul,div_zero]
    have := dp
    positivity
  have pp := lt_of_lt_of_le p hrR
  apply (div_le_iff₀ (by positivity : 0 < 2*r*R)).mpr
  have le := (clip hr hl).trans (rawBound hr hl)
  linarith [mul_nonneg dp.le (mul_nonneg hr (sub_nonneg.mpr hrR))]

theorem outsideLarge (ht : cap ≤ t) (hu : 0 ≤ u) (hl : 0 ≤ l)
    (he : 0 ≤ e) (hb : 0 ≤ b) : drop t u l e b ≤ 0 := by
  have h : F (t+u) (l+e) ≤ F t l := by
    unfold F
    rw [min_eq_right ht,min_eq_right (by linarith : cap ≤ t+u)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (qAnti cp.le hl he) zp.le)
  unfold drop
  linarith [fNonneg hu (add_nonneg he hb)]

theorem insideLarge (ht : 0 ≤ t) (hu : cap ≤ u) (hl : 0 ≤ l)
    (he : 0 ≤ e) (hb : 0 ≤ b) : drop t u l e b ≤ delta*u^2 := by
  have up := cp.le.trans hu
  have h : F (t+u) (l+e) ≤ delta*cap^2 := by
    rw [F,min_eq_right (by linarith : cap ≤ t+u)]
    exact rawBound cp.le (add_nonneg hl he)
  unfold drop
  linarith [fNonneg ht hl,fNonneg up (add_nonneg he hb),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ cp.le hu 2) dp.le]

/-- Pair contribution for both n=0 (b=0) and n=1 (b=T+v). -/
theorem secondary (ht : 0 ≤ t) (hu : 0 ≤ u) (hl : 0 ≤ l) (he : 0 ≤ e)
    (hb : 0 ≤ b) (tq : t ≤ cap) (uq : u ≤ cap) :
    drop t u l e b ≤ 2*eps*t*u + zeta*(2*t^2*u/(t+l)+(u^2-Q u b)) := by
  have main := clip (add_nonneg ht hu) (add_nonneg hl he)
  have old : F t l = raw t l := by rw [F,min_eq_left tq]
  have new : F u (e+b) = raw u (e+b) := by rw [F,min_eq_left uq]
  rw [drop,old,new]
  unfold raw at *
  linarith [mul_le_mul_of_nonneg_left (cut ht hu hl he) zp.le,
    mul_le_mul_of_nonneg_left (qConvexDrop hu he hb) zp.le]

theorem outsideSaving (ht : 0 < t) (hu : 0 ≤ u) (hl : 0 ≤ l) (he : 0 ≤ e)
    (hb : 0 ≤ b) (tq : t ≤ cap) (uq : u ≤ cap) :
    drop t u l e b ≤ 2*t*u*(delta-zeta*(l/(t+l))) + zeta*u^2 := by
  have f := secondary ht.le hu hl he hb tq uq
  have id : 2*t^2*u/(t+l) = 2*t*u*(1-l/(t+l)) := by field_simp; ring
  rw [id] at f
  rw [← ez]
  linarith [mul_nonneg zp.le (qNonneg hu hb)]

/-- Use only the length that survives clipping. -/
theorem insideSaving (ht : 0 ≤ t) (hu : 0 ≤ u) (hl : 0 ≤ l) (he : 0 ≤ e)
    (hb : 0 ≤ b) (tq : t ≤ cap) (uq : u ≤ cap) (ea : e ≤ a) :
    drop t u l e b ≤ 2*t*u*(delta-zeta*(e/(cap+a))) + zeta*u^2 := by
  let v := min (t+u) cap - t
  have v0 : 0 ≤ v := sub_nonneg.mpr (le_min (by linarith) tq)
  have vu : v ≤ u := by unfold v; linarith [min_le_left (t+u) cap]
  have vq : t+v ≤ cap := by unfold v; linarith [min_le_right (t+u) cap]
  have bound : (t+v)/(t+v+(l+e)) ≤ 1 - e/(cap+a) := by
    have q := cp
    have a0 := he.trans ea
    have nn : 0 ≤ 1 - e/(cap+a) := by
      exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith))
    by_cases zero : t+v = 0
    · simpa [zero] using nn
    have tp : 0 < t+v := lt_of_le_of_ne (by linarith) (Ne.symm zero)
    have h : (t+v)/(t+v+(l+e)) ≤ (t+v)/(t+v+e) :=
      div_le_div_of_nonneg_left tp.le (by positivity) (by linarith)
    apply h.trans
    have le := div_le_div_of_nonneg_left he
      (show 0 < t+v+e by positivity) (show t+v+e ≤ cap+a by linarith)
    rw [show (t+v)/(t+v+e) = 1-e/(t+v+e) by field_simp; ring]
    linarith
  have up : 2*t*v+v^2 ≤ 2*t*u+u^2 := by nlinarith
  have low := increment ht v0 (add_nonneg hl he)
  have est := low.trans (mul_le_mul up bound (by positivity) (by positivity))
  have top : F (t+u) (l+e) = raw (t+v) (l+e) := by unfold F v; ring_nf
  rw [drop,top,F,F,min_eq_left tq,min_eq_left uq]
  unfold raw
  rw [← ez]
  have frac : 0 ≤ e/(cap+a) := by have := cp; have := he.trans ea; positivity
  linarith [mul_le_mul_of_nonneg_left est zp.le,
    mul_le_mul_of_nonneg_left (qAnti ht hl he) zp.le,
    mul_le_mul_of_nonneg_left up ep.le,mul_nonneg zp.le (qNonneg hu (add_nonneg he hb)),
    mul_nonneg (mul_nonneg zp.le (sq_nonneg u)) frac]

#print axioms valueRange
#print axioms secondary
#print axioms outsideSaving
#print axioms insideSaving
end
end Aloha.Shape
