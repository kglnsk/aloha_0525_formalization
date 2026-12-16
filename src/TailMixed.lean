import TailPrices

/-! On both tails the mixed tests are implied by a single scalar
inequality. In particular no division by b is needed. -/
namespace Aloha.Tail
open Price Pricing Scalar Shape
noncomputable section

variable {a h b : ℝ} {n : Profile}

theorem hitZero (p : Basic n) (a : ℝ) : hit0 a n 0 = n.d0 := by
  have r : 0 ≤ rebate 0 := by norm_num [rebate,solo,rad,cap]
  simp [hit0,hit,candidate,near,middle,far,p0,min_eq_left r,p.ds_le,
    max_eq_right p.d0_nn]

theorem hitCap (p : Prices a h n) (ap : 0 < a) (bn : 0 ≤ b) : hit0 a n b ≤ n.d0 := by
  have f := p.verified.basic
  have z : ((0:ℝ)/a)=0 := zero_div _
  have sl : Slope (n.c+n.ac*(0/a)) (Scalar.F0 n) (n.ads/a) := by simpa using p.slopeS
  rw [← hitZero f a]
  unfold hit0
  apply hitAnti (b:=n.ads/a) (a:=n.ad/a) le_rfl bn
  · exact p.slope0
  · exact sl
  · exact le_rfl
  · rw [z,mul_zero,add_zero]
    exact le_add_of_nonneg_right (mul_nonneg f.ac_nn (div_nonneg bn ap.le))
  · apply le_of_eq; ring
  · apply le_of_eq; ring

theorem piBound (bn : 0 ≤ b) : Pi b ≤ lamR := by
  have p := le_min bn (by norm_num [y0] : 0 ≤ y0)
  exact mul_le_mul_of_nonneg_left (sub_le_self _ p) mupos.le

theorem mixedEnough (p : Prices a h n) (ap : 0 < a) (bn : 0 ≤ b) (ba : b ≤ a)
    (z : n.aG = 0) (gg : n.G0 ≤ beta) (ys : Y0 a b n ≤ delta)
    (yo : Y1 a b n ≤ delta) (yp : Ypast a n ≤ delta)
    (ds : survivorRate b ≤ n.d0)
    (zz : 2*(delta+eta-n.bonus)-psi+n.G0/2 ≤ h)
    (score : I0 a b h n+n.gs+n.d0+(a-b)*(delta+eta) ≤ 0) : Mixed a b h n := by
  have f := p.verified.basic
  have cn := sub_nonneg.mpr ba
  have en : 0 ≤ eta := by norm_num [eta]
  have gg0 := f.gs_nn
  have d0 := f.d0_nn
  have D : dotG a n = 0 := by rw [dotG,z,zero_div]
  have q : I a b h n ≤ I0 a b h n := by
    rw [I,D]
    linarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr gg) bn]
  have si : Iin a b h n ≤ 0 := by
    rw [Iin,TwoClasses.Iin,D]
    linarith only [mul_le_mul_of_nonneg_left ys cn,score,gg0,d0,q,mul_nonneg cn en]
  refine ⟨?_,?_,?_,?_,?_,si,?_⟩
  · linarith only [score,hitCap p ap bn,mul_le_mul_of_nonneg_left f.d1_le cn]
  · linarith only [score,gg0,ds,mul_le_mul_of_nonneg_left
      (by norm_num [solo,delta] : solo ≤ delta) cn]
  · linarith only [score,d0,mul_le_mul_of_nonneg_left
      ((piBound bn).trans (by norm_num [lamR,mu,L,delta] : lamR ≤ delta)) cn]
  · linarith only [score,gg0,d0,mul_le_mul_of_nonneg_left yp cn,mul_nonneg cn en,
      mul_nonneg betaPos.le bn,(by norm_num [psi,eta] : psi ≤ eta)]
  · rw [Iout,TwoClasses.Iout,D]
    linarith only [score,q,gg0,d0,mul_le_mul_of_nonneg_left yo cn,mul_nonneg cn en]
  · have g := f.sigma_nn
    have e : 0 ≤ extra a n := by unfold extra; split <;> first | exact g | exact le_rfl
    have lim : Z2 a b h n ≤ 0 := by
      rw [Z2,D]
      linarith only [zz,mul_nonneg (add_nonneg g e) bn]
    have hn := p.nonneg
    have lo : Zin a b h n ≤ 0 := by
      have u : 0 ≤ h-initial a := by
        linarith [p.cap1,(initial_range a).2,f.G1_nn]
      rw [Zin,TwoClasses.Zin,D]
      unfold TwoClasses.R1
      exact sub_nonpos.mpr (le_trans (sub_nonpos.mpr (le_trans lim (by positivity))) (by positivity))
    have hi : Zout a b h n ≤ 0 := by
      have u : 0 ≤ h-upper a-n.G1/2 := by linarith [p.cap1]
      rw [Zout,TwoClasses.Zout]
      unfold TwoClasses.R0
      exact sub_nonpos.mpr (le_trans (sub_nonpos.mpr (le_trans lim (by positivity))) (by positivity))
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos bn si)
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (max_le lo hi))

end
end Aloha.Tail
