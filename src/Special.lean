import Local
/-! Special orders and the remaining hit price. -/
namespace Aloha.Shape
open Price
noncomputable section

structure Special (a D sigma bonusP Gs : ℝ) : Prop where
  long : Gs + 2*cap*sigma ≤ D-zeta
  short : bonusP+(cap+a)*sigma ≤ zeta
  sigma0 : 0 ≤ sigma
  bonus0 : 0 ≤ bonusP
  gs : 0 ≤ Gs
  dc : delta ≤ D

variable {a t u l e R v w' D sigma B Gs : ℝ}

theorem Special.pay (s : Special a D sigma B Gs) (w : w'+e ≤ a) :
    0 ≤ delta-sigma*(w'+e)-B := by
  have := mul_le_mul_of_nonneg_left (show w'+e ≤ cap+a by linarith [cp]) s.sigma0
  linarith [s.short,ez,ep]

theorem Special.saving (s : Special a D sigma B Gs) (an : 0 ≤ a)
    (ht : 0 < t) (hl : 0 ≤ l) (_he : 0 ≤ e) :
    B*(l/(t+l)) + sigma*e ≤ zeta * max (l/(t+l)) (e/(cap+a)) := by
  have q := cp
  let m := max (l/(t+l)) (e/(cap+a))
  have g : 0 ≤ m := (show 0 ≤ l/(t+l) by positivity).trans (le_max_left _ _)
  have f : e ≤ m*(cap+a) := (div_le_iff₀ (by positivity)).mp (le_max_right _ _)
  have h : l/(t+l) ≤ m := le_max_left _ _
  change _ ≤ zeta*m
  linarith [mul_le_mul_of_nonneg_left f s.sigma0,mul_le_mul_of_nonneg_left h s.bonus0,
    mul_le_mul_of_nonneg_right s.short g]

theorem Special.combined (s : Special a D sigma B Gs) (ht : 0 < t) (hu : 0 ≤ u)
    (hl : 0 ≤ l) (he : 0 ≤ e) (hb : 0 ≤ v) (rt : t ≤ R) (uw : u ≤ w')
    (wa : w'+e ≤ a) (tc : t ≤ cap) (uc : u ≤ cap) :
    drop t u l e (R+l+v) ≤ D*u*w' + 2*u*t*(delta-sigma*(w'+e)) -
      Gs*u^2 - 2*t*u*B*(l/(t+l)) := by
  have rn := ht.trans_le rt
  have vn : 0 ≤ R+l+v := by positivity
  have hi := outsideSaving ht hu hl he vn tc uc
  have hj := insideSaving ht.le hu hl he vn tc uc (a := a) (by linarith)
  have w0 := hu.trans uw
  have l1 : Gs + 2*t*sigma ≤ D-zeta := by
    linarith [s.long,mul_le_mul_of_nonneg_right tc s.sigma0]
  have pay : zeta*u^2+2*u*t*sigma*w'+Gs*u^2 ≤ D*u*w' := by
    linarith [mul_le_mul_of_nonneg_right l1 (mul_nonneg hu w0),
      mul_nonneg (mul_nonneg (add_nonneg zp.le s.gs) hu) (sub_nonneg.mpr uw)]
  have l2 := s.saving (by linarith) ht hl he
  have gain := mul_le_mul_of_nonneg_left l2 (mul_nonneg ht.le hu)
  rcases le_total (l/(t+l)) (e/(cap+a)) with x|x
  · rw [max_eq_right x] at gain
    linarith
  · rw [max_eq_left x] at gain
    linarith

/-- All lengths including zero, and both clipping regimes. -/
theorem Special.bad (s : Special a D sigma B Gs) (ht : 0 ≤ t) (hu : 0 ≤ u)
    (hl : 0 ≤ l) (he : 0 ≤ e) (hb : 0 ≤ v) (rt : t ≤ R)
    (uw : u ≤ w') (wa : w'+e ≤ a) :
    drop t u l e (R+l+v) ≤ D*u*w' + 2*u*t*(delta-sigma*(w'+e)) := by
  have w0 := hu.trans uw
  have r := ht.trans rt
  have b : 0 ≤ R+l+v := by positivity
  have dn := dp.le.trans s.dc
  have p := s.pay wa
  have pay : 0 ≤ 2*u*t*(delta-sigma*(w'+e)) :=
    mul_nonneg (by positivity) (by linarith [s.bonus0])
  by_contra n
  have np : 0 < drop t u l e (R+l+v) - D*u*w' := by linarith
  rcases ht.eq_or_lt with z|tp
  · have old := fNonneg ht hl
    have new := fNonneg hu (add_nonneg he b)
    have capB := (clip hu (add_nonneg hl he)).trans (rawBound hu (add_nonneg hl he))
    have cov : delta*u^2 ≤ D*u*w' := by
      linarith [mul_le_mul_of_nonneg_right s.dc (sq_nonneg u),
        mul_nonneg (mul_nonneg dn hu) (sub_nonneg.mpr uw)]
    unfold drop at np
    rw [← z,zero_add] at np
    rw [← z] at old
    linarith
  · obtain ⟨tc,uc⟩ := uncapped tp hu hl he b uw s.dc np le_rfl
    have bound := s.combined tp hu hl he hb rt uw wa tc.le uc.le
    have bp := s.bonus0
    linarith [mul_nonneg s.gs (sq_nonneg u),
      show 0 ≤ 2*t*u*B*(l/(t+l)) by positivity]

theorem Special.vertex (s : Special a D sigma B Gs) (ht : 0 < t) (hu : 0 ≤ u)
    (hl : 0 ≤ l) (he : 0 ≤ e) (hb : 0 ≤ v) (rt : t ≤ R) (uw : u ≤ w')
    (wa : w'+e ≤ a) (pos : 0 < rate (specialN t u l e R v w' D sigma B) t R) :
    rate (specialN t u l e R v w' D sigma B) t R ≤
      2*B*share u R l-Gs*(share u R l)^2 := by
  obtain ⟨np,eq⟩ := ratePositive ht rt pos
  have rn := ht.trans_le rt
  have wn := hu.trans uw
  have vn : 0 ≤ R+l+v := by positivity
  have le : specialN t u l e R v w' D sigma B ≤ drop t u l e (R+l+v)-D*u*w' := by
    unfold specialN
    linarith [mul_nonneg (mul_nonneg hu ht.le) (s.pay wa)]
  obtain ⟨tc,uc⟩ := uncapped ht hu hl he vn uw s.dc np le
  have pay := s.combined ht hu hl he hb rt uw wa tc.le uc.le
  obtain ⟨_,f,_,g⟩ := geometry ht hu hl rt
  rw [show 2*t^2*u/(t+l) = 2*t*u*(1-l/(t+l)) by field_simp; ring] at f
  rw [eq]
  apply (div_le_iff₀ (by positivity : 0 < t*R)).mpr
  unfold specialN
  linarith [mul_le_mul_of_nonneg_left f s.bonus0,mul_le_mul_of_nonneg_left g s.gs]

theorem subtractDegree {L P A E s : ℝ} (sn : 0 ≤ s)
    (h : L ≤ 2*P*s-A*s^2) :
    L - 2*E*s ≤ 2*max (P-E) 0*s - A*s^2 := by
  linarith [mul_le_mul_of_nonneg_right (le_max_left (P-E) 0) sn]

theorem specialMatrix {m j E g B Gs : ℝ} (m0 : 0 ≤ m) (j2 : j ≤ 2)
    (b0 : 0 ≤ B) (e : m*B/4 ≤ E) (base : B^2 ≤ g*Gs) :
    (j+m)*(max (B-E) 0)^2 ≤ 2*g*Gs ∧ (max (B-E) 0)^2 ≤ g*Gs := by
  have en : 0 ≤ E := le_trans (by positivity) e
  have aux : 0 ≤ g*Gs := le_trans (sq_nonneg _) base
  have small := pow_le_pow_left₀ (le_max_right (B-E) 0)
    (max_le (by linarith : B-E ≤ B) b0) 2
  refine ⟨?_,small.trans base⟩
  rcases le_total (B-E) 0 with l|l
  · rw [max_eq_right l]
    linarith
  rw [max_eq_left l]
  by_cases high : 4 ≤ m
  · have := mul_le_mul_of_nonneg_right high b0
    have z : B-E = 0 := by linarith
    rw [z]
    linarith
  have hi : B-E ≤ (1-m/4)*B := by linarith
  have sq := pow_le_pow_left₀ l hi 2
  have p := mul_le_mul_of_nonneg_left sq (show 0 ≤ 2+m by positivity)
  have rem : 0 ≤ m^2 * B^2 * (6-m) := by
    have := (show 0 ≤ 6-m by linarith)
    positivity
  linarith [mul_le_mul_of_nonneg_right j2 (sq_nonneg (B-E))]

theorem specialCap {s L g Gs B : ℝ} (gs : 0 ≤ Gs) (gg : 0 ≤ g)
    (base : B^2 ≤ g*Gs) (l : L ≤ 2*B*s-Gs*s^2) : L ≤ g := by
  rcases gs.eq_or_lt with z|p
  · rw [← z,mul_zero] at base
    have zb : B = 0 := by nlinarith
    rw [zb,← z] at l
    linarith
  · apply (mul_le_mul_iff_right₀ p).mp
    linarith [mul_le_mul_of_nonneg_left l p.le,sq_nonneg (B-Gs*s)]

#print axioms Special.bad
#print axioms Special.vertex
#print axioms specialMatrix
#print axioms specialCap
end
end Aloha.Shape
