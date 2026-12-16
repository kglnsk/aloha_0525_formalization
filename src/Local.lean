import Overlap
/-!
T' is denoted by R, T by R+l and C+G by D.
All bounds are established before summing over vertices.
-/
namespace Aloha.Shape
open Price
noncomputable section

def share (u R l : ℝ) := u/(R+l)
def rate (N t R : ℝ) := max N 0/(t*R)
def idleN (t u l e w D pay : ℝ) :=
  drop t u l e 0 - 2*u*survivor t - D*u*w - 2*u*t*pay
def busyN (t u l e R v w' D d tauMax : ℝ) :=
  drop t u l e (R+l+v) - D*u*w' - 2*u*t*d - 2*delta*tauMax*u*v
def specialN (t u l e R v w' D sigma bonusP : ℝ) :=
  drop t u l e (R+l+v) - D*u*w' - 2*u*t*(delta-sigma*(w'+e)-bonusP)

variable {t u l e R w D pay v w' d c tauMax : ℝ}

theorem geometry (ht : 0 < t) (hu : 0 ≤ u) (hl : 0 ≤ l) (rt : t ≤ R) :
    0 ≤ share u R l ∧
    2*t^2*u/(t+l) ≤ 2*t*R*share u R l ∧
    t*R*share u R l ≤ t*u ∧ t*R*(share u R l)^2 ≤ u^2 := by
  have r := ht.trans_le rt
  unfold share
  refine ⟨by positivity,?_,?_,?_⟩
  · field_simp
    linarith [mul_nonneg (mul_nonneg hu hl) (sub_nonneg.mpr rt),
      mul_nonneg (mul_nonneg (mul_nonneg ht.le hu) hl) (sub_nonneg.mpr rt)]
  · field_simp
    linarith [mul_nonneg hu hl,mul_nonneg (mul_nonneg ht.le hu) hl]
  · have le : t*R ≤ (R+l)^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr rt) r.le,mul_nonneg r.le hl]
    field_simp
    linarith [mul_le_mul_of_nonneg_right le (sq_nonneg u)]

theorem ratePositive {N : ℝ} (_ht : 0 < t) (_rt : t ≤ R) (pos : 0 < rate N t R) :
    0 < N ∧ rate N t R = N/(t*R) := by
  have n : 0 < N := by
    by_contra h
    rw [rate,max_eq_right (le_of_not_gt h),zero_div] at pos
    exact (lt_irrefl _ pos)
  exact ⟨n,by rw [rate,max_eq_left n.le]⟩

theorem uncapped {b N : ℝ} (ht : 0 < t) (hu : 0 ≤ u) (hl : 0 ≤ l) (he : 0 ≤ e)
    (hb : 0 ≤ b) (uw : u ≤ w) (dc : delta ≤ D)
    (pos : 0 < N) (le : N ≤ drop t u l e b - D*u*w) : t < cap ∧ u < cap := by
  have dn := dp.le.trans dc
  have wn := hu.trans uw
  have cov : delta*u^2 ≤ D*u*w := by
    linarith [mul_le_mul_of_nonneg_right dc (sq_nonneg u),
      mul_nonneg (mul_nonneg dn hu) (sub_nonneg.mpr uw)]
  constructor
  · by_contra n
    linarith [outsideLarge (le_of_not_gt n) hu hl he hb,mul_nonneg (mul_nonneg dn hu) wn]
  · by_contra n
    linarith [insideLarge ht.le (le_of_not_gt n) hl he hb]

theorem idleShort (ht : 0 < t) (hu : 0 ≤ u) (hl : 0 ≤ l) (he : 0 ≤ e)
    (rt : t ≤ R) (uw : u ≤ w) (tc : t+u ≤ cap) (de : eps ≤ d)
    (cn : 0 ≤ c) (cd : c ≤ D) (price : candidate D d c w ≤ pay) :
    idleN t u l e w D pay ≤ t*R*(2*(delta-d)*share u R l-(D-c)*(share u R l)^2) := by
  have le := secondary ht.le hu hl he (le_refl 0) (by linarith) (by linarith)
  rw [zero_right,sub_self,add_zero] at le
  have cost := idleBudget ht.le hu uw tc cn cd price
  obtain ⟨_,f,g,h⟩ := geometry ht hu hl rt
  have a := mul_le_mul_of_nonneg_left f zp.le
  have b := mul_le_mul_of_nonneg_left g (sub_nonneg.mpr de)
  have f' := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr cd)
  unfold idleN
  rw [← ez]
  linarith [mul_le_mul_of_nonneg_left cost hu]

theorem idleVertex (ht : 0 < t) (hu : 0 ≤ u) (hl : 0 ≤ l) (he : 0 ≤ e)
    (rt : t ≤ R) (uw : u ≤ w) (de : eps ≤ d) (dc : delta ≤ D)
    (cn : 0 ≤ c) (cd : c ≤ D) (price : candidate D d c w ≤ pay) (pn : 0 ≤ pay)
    (pos : 0 < rate (idleN t u l e w D pay) t R) :
    rate (idleN t u l e w D pay) t R ≤ 2*(delta-d)*share u R l-(D-c)*(share u R l)^2 := by
  obtain ⟨np,eq⟩ := ratePositive ht rt pos
  have bound : idleN t u l e w D pay ≤ drop t u l e 0-D*u*w := by
    unfold idleN
    linarith [mul_nonneg hu (survivorNonneg t),mul_nonneg (mul_nonneg hu ht.le) pn]
  obtain ⟨tq,uq⟩ := uncapped ht hu hl he (le_refl 0) uw dc np bound
  let a := min t (cap-u)
  have ap : 0 < a := lt_min ht (sub_pos.mpr uq)
  have at' : a ≤ t := min_le_left _ _
  have aq : a+u ≤ cap := by unfold a; linarith [min_le_right t (cap-u)]
  have top : min (t+u) cap = min (a+u) cap := by
    unfold a
    rcases le_total t (cap-u) with l|l
    · rw [min_eq_left l]
    · rw [min_eq_right l,min_eq_right (show cap ≤ t+u by linarith),
        show cap-u+u=cap by ring,min_self]
  have change : idleN t u l e w D pay ≤ idleN a u l e w D pay := by
    have old : F a l ≤ F t l := by
      rw [F,F,min_eq_left tq.le,min_eq_left (at'.trans tq.le)]
      exact rawMono ap.le at' hl
    have same : F (t+u) (l+e) = F (a+u) (l+e) := by rw [F,F,top]
    unfold idleN drop
    rw [same]
    linarith [mul_le_mul_of_nonneg_left (survivorMono at') hu,
      mul_nonneg (mul_nonneg hu (sub_nonneg.mpr at')) pn]
  have r := ht.trans_le rt
  rw [eq]
  calc
    _ ≤ idleN t u l e w D pay/(a*R) :=
      div_le_div_of_nonneg_left np.le (by positivity) (mul_le_mul_of_nonneg_right at' r.le)
    _ ≤ _ := (div_le_iff₀ (by positivity : 0 < a*R)).mpr (by
      rw [mul_comm _ (a*R)]
      exact change.trans (idleShort ap hu hl he (at'.trans rt) uw aq de cn cd price))

theorem tangentScale {pi tauM : ℝ} (ht : 0 < t) (hu : 0 ≤ u) (hl : 0 ≤ l)
    (rt : t ≤ R) (vn : 0 ≤ v) (tm : tauM ≤ tauMax) (tn : 0 ≤ tauMax)
    (tan : pi*u^2-2*tauM*u*(R+l+v) ≤ Q u (R+l+v)) :
    t*R*(pi*share u R l^2-2*tauM*share u R l) ≤ Q u (R+l+v)+2*tauMax*u*v := by
  have r := ht.trans_le rt
  have T : 0 < R+l := by positivity
  have p := mul_le_mul_of_nonneg_left tm (mul_nonneg hu vn)
  have n := qNonneg hu (show 0 ≤ R+l+v by positivity)
  have le : t*R ≤ (R+l)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr rt) r.le,mul_nonneg r.le hl]
  let q := Q u (R+l+v)+2*tauMax*u*v
  have base : pi*u^2-2*tauM*u*(R+l) ≤ q := by unfold q; linarith
  have pos : 0 ≤ q := by unfold q; positivity
  have eq : t*R*(pi*share u R l^2-2*tauM*share u R l) =
      (pi*u^2-2*tauM*u*(R+l))*(t*R/(R+l)^2) := by
    unfold share
    field_simp
  rw [eq]
  exact (mul_le_mul_of_nonneg_right base (by positivity : 0 ≤ t*R/(R+l)^2)).trans
    (mul_le_of_le_one_right pos ((div_le_one (by positivity)).mpr le))

theorem busyVertex {pi tauM : ℝ} (ht : 0 < t) (hu : 0 ≤ u) (hl : 0 ≤ l)
    (he : 0 ≤ e) (rt : t ≤ R) (uw : u ≤ w') (vn : 0 ≤ v)
    (de : eps ≤ d) (dc : delta ≤ D) (tm : tauM ≤ tauMax) (tn : 0 ≤ tauMax)
    (tan : pi*u^2-2*tauM*u*(R+l+v) ≤ Q u (R+l+v))
    (pos : 0 < rate (busyN t u l e R v w' D d tauMax) t R) :
    rate (busyN t u l e R v w' D d tauMax) t R ≤
      2*(delta-d+zeta*tauM)*share u R l-(D-zeta+zeta*pi)*(share u R l)^2 := by
  obtain ⟨np,eq⟩ := ratePositive ht rt pos
  have r := ht.trans_le rt
  have bn : 0 ≤ R+l+v := by positivity
  have h := ep.le.trans de
  have dd := dp
  have z := zp
  have bound : busyN t u l e R v w' D d tauMax ≤ drop t u l e (R+l+v) - D*u*w' := by
    unfold busyN
    linarith [show 0 ≤ u*t*d by positivity,show 0 ≤ delta*tauMax*u*v by positivity]
  obtain ⟨tq,uq⟩ := uncapped ht hu hl he bn uw dc np bound
  have sq := secondary ht.le hu hl he bn tq.le uq.le
  obtain ⟨_,f,g,k⟩ := geometry ht hu hl rt
  have a := mul_le_mul_of_nonneg_left f z.le
  have b := mul_le_mul_of_nonneg_left g (sub_nonneg.mpr de)
  have dz : zeta ≤ delta := by linarith [ez,ep]
  have c := mul_le_mul_of_nonneg_left k (sub_nonneg.mpr (dz.trans dc))
  have d0 := mul_le_mul_of_nonneg_right uw (mul_nonneg (dd.le.trans dc) hu)
  have extra := mul_le_mul_of_nonneg_right dz (show 0 ≤ tauMax*u*v by positivity)
  have tg := mul_le_mul_of_nonneg_left (tangentScale ht hu hl rt vn tm tn tan) z.le
  rw [eq]
  apply (div_le_iff₀ (by positivity : 0 < t*R)).mpr
  unfold busyN
  have lin := congrArg (fun y => y * (t*R*share u R l)) ez
  linarith

#print axioms idleVertex
#print axioms busyVertex
end
end Aloha.Shape
