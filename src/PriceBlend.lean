import RealPrices
namespace Aloha.Pricing
open Price Matrix
noncomputable section

theorem lerp_det {t g h A B u v : ℝ} (s : 0 ≤ t) (e : t ≤ 1) (g0 : 0 ≤ g) (h0 : 0 ≤ h)
    (a0 : 0 ≤ A) (b0 : 0 ≤ B) (u0 : 0 ≤ u) (v0 : 0 ≤ v) (x : u^2 ≤ g*A) (y : v^2 ≤ h*B) :
    (lerp t u v)^2 ≤ lerp t g h * lerp t A B := by
  have l : Cone 1 g A u := ⟨g0,a0,by simpa [max_eq_left u0] using x⟩
  have r : Cone 1 h B v := ⟨h0,b0,by simpa [max_eq_left v0] using y⟩
  simpa [max_eq_left (lerp_nonneg s e u0 v0)] using (l.chord r zero_le_one s e).determinant

set_option maxHeartbeats 1500000 in
theorem Basic.mix {x y : Profile} {t : ℝ} (hx : Basic x) (hy : Basic y)
    (s : 0 ≤ t) (e : t ≤ 1) : Basic (segment x y t) := by
  refine ⟨lerp_nonneg s e hx.g0_nn hy.g0_nn,
    lerp_nonneg s e hx.g1_nn hy.g1_nn,
    lerp_nonneg s e hx.G0_nn hy.G0_nn,
    lerp_nonneg s e hx.G1_nn hy.G1_nn,
    lerp_nonneg s e hx.d0_nn hy.d0_nn,
    lerp_nonneg s e hx.d1_nn hy.d1_nn,
    lerp_nonneg s e hx.C0_nn hy.C0_nn,
    lerp_nonneg s e hx.C1_nn hy.C1_nn,
    lerp_nonneg s e hx.ds_nn hy.ds_nn,
    lerp_nonneg s e hx.sigma_nn hy.sigma_nn,
    lerp_nonneg s e hx.ad_nn hy.ad_nn,
    lerp_nonneg s e hx.aG_nn hy.aG_nn,
    lerp_nonneg s e hx.ac_nn hy.ac_nn,
    lerp_nonneg s e hx.c_nn hy.c_nn,
    lerp_nonneg s e hx.ads_nn hy.ads_nn,
    lerp_nonneg s e hx.bonus_nn hy.bonus_nn,
    lerp_nonneg s e hx.mix_nn hy.mix_nn,
    lerp_nonneg s e hx.Gs_nn hy.Gs_nn,
    lerp_nonneg s e hx.gs_nn hy.gs_nn,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have H := lerp_mono s e hx.lower hy.lower
    simp only [Pricing.segment,lerp] at H ⊢
    linarith only [H]
  · have H := lerp_mono s e hx.upper hy.upper
    simp only [Pricing.segment,lerp] at H ⊢
    linarith only [H]
  · have H := lerp_mono s e hx.eps0 hy.eps0
    simp only [Pricing.segment,lerp] at H ⊢
    linarith only [H]
  · have H := lerp_mono s e hx.eps1 hy.eps1
    simp only [Pricing.segment,lerp] at H ⊢
    linarith only [H]
  · have H := lerp_mono s e hx.epss hy.epss
    simp only [Pricing.segment,lerp] at H ⊢
    linarith only [H]
  · have H := lerp_mono s e hx.ds_le hy.ds_le
    simp only [Pricing.segment,lerp] at H ⊢
    linarith only [H]
  · have H := lerp_mono s e hx.d0_le hy.d0_le
    simp only [Pricing.segment,lerp] at H ⊢
    linarith only [H]
  · have H := lerp_mono s e hx.d1_le hy.d1_le
    simp only [Pricing.segment,lerp] at H ⊢
    linarith only [H]
  · have H := lerp_mono s e hx.dstar_le hy.dstar_le
    simp only [Pricing.segment,lerp] at H ⊢
    linarith only [H]
  · have H := lerp_mono s e hx.aG_le hy.aG_le
    simp only [Pricing.segment,lerp] at H ⊢
    linarith only [H]
  · have H := lerp_mono s e hx.c_le hy.c_le
    simp only [Pricing.segment,lerp] at H ⊢
    linarith only [H]
  · have H := lerp_mono s e hx.overlap hy.overlap
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (le_min (lerp_mono s e (min_le_left x.c x.C0) (min_le_left y.c y.C0))
              (lerp_mono s e (min_le_right x.c x.C0) (min_le_right y.c y.C0)))
      (by norm_num [cap,rad] : 0 ≤ cap - rad))
    unfold lerp at H ⊢
    linarith only [H]
  · have H := lerp_mono s e hx.gs_le hy.gs_le
    simp only [Pricing.segment,lerp] at H ⊢
    linarith only [H]
  · have H := lerp_mono s e hx.Gs_le hy.Gs_le
    simp only [Pricing.segment,lerp] at H ⊢
    linarith only [H]
  · exact lerp_det s e hx.gs_nn hy.gs_nn hx.Gs_nn hy.Gs_nn hx.bonus_nn hy.bonus_nn
      hx.secondary hy.secondary
  · have H := lerp_mono s e hx.bonus_le hy.bonus_le
    simp only [Pricing.segment,lerp] at H ⊢
    linarith only [H]
  · have H := lerp_mono s e hx.mix_le hy.mix_le
    simp only [Pricing.segment,lerp] at H ⊢
    linarith only [H]
  · have H := lerp_mono s e hx.mix_a hy.mix_a
    simp only [Pricing.segment,lerp] at H ⊢
    linarith only [H]
  · have H := lerp_mono s e hx.mix_b hy.mix_b
    simp only [Pricing.segment,lerp] at H ⊢
    linarith only [H]
  · have H := lerp_mono s e hx.sigma_le hy.sigma_le
    simp only [Pricing.segment,lerp] at H ⊢
    linarith only [H]
  · have H := lerp_mono s e hx.room0 hy.room0
    simp only [Pricing.segment,lerp] at H ⊢
    linarith only [H]
  · have H := lerp_mono s e hx.C1_ge hy.C1_ge
    simp only [Pricing.segment,lerp] at H ⊢
    linarith only [H]
  · have H := lerp_mono s e hx.room1 hy.room1
    simp only [Pricing.segment,lerp] at H ⊢
    linarith only [H]
  · have H := lerp_mono s e hx.cold_le hy.cold_le
    simp only [Pricing.segment,lerp] at H ⊢
    linarith only [H]
  · have H := lerp_mono s e hx.tangent hy.tangent
    simp only [Pricing.segment,lerp] at H ⊢
    linarith only [H]
  · have H := lerp_mono s e hx.roomSec hy.roomSec
    simp only [Pricing.segment,lerp] at H ⊢
    linarith only [H]
  · have H := lerp_det s e hx.g0_nn hy.g0_nn (sub_nonneg.mpr hx.aG_le)
      (sub_nonneg.mpr hy.aG_le) (by linarith [hx.d0_le]) (by linarith [hy.d0_le]) hx.off0 hy.off0
    simp only [Pricing.segment,lerp] at H ⊢
    linarith only [H]
  · have H := lerp_det s e hx.g0_nn hy.g0_nn hx.G0_nn hy.G0_nn
      (by linarith [hx.d0_le,hx.ad_nn]) (by linarith [hy.d0_le,hy.ad_nn]) hx.on0 hy.on0
    simp only [Pricing.segment,lerp] at H ⊢
    linarith only [H]
  · have H := lerp_det s e hx.g1_nn hy.g1_nn hx.G1_nn hy.G1_nn
      (by linarith [hx.d1_le,hx.ad_nn]) (by linarith [hy.d1_le,hy.ad_nn]) hx.on1 hy.on1
    simp only [Pricing.segment,lerp] at H ⊢
    linarith only [H]

end
end Aloha.Pricing
