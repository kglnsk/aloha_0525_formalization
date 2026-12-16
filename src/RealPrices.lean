import PriceLift

/-! The 22 interpolated fields, now in ℝ. Positive prices, linear conditions
and the four extra determinants are exported separately from the rows. -/
namespace Aloha.Pricing
open Price Matrix
noncomputable section

structure Profile where
  a : ℝ
  ell0 : ℝ
  ell1 : ℝ
  g0 : ℝ
  g1 : ℝ
  G0 : ℝ
  G1 : ℝ
  d0 : ℝ
  d1 : ℝ
  C0 : ℝ
  C1 : ℝ
  ds : ℝ
  sigma : ℝ
  ad : ℝ
  aG : ℝ
  ac : ℝ
  c : ℝ
  ads : ℝ
  bonus : ℝ
  mix : ℝ
  Gs : ℝ
  gs : ℝ

def profile (n : Numeric.Node) : Profile where
  a := n.a
  ell0 := n.ell0
  ell1 := n.ell1
  g0 := n.g0
  g1 := n.g1
  G0 := n.G0
  G1 := n.G1
  d0 := n.d0
  d1 := n.d1
  C0 := n.C0
  C1 := n.C1
  ds := n.ds
  sigma := n.sigma
  ad := n.ad
  aG := n.aG
  ac := n.ac
  c := n.c
  ads := n.ads
  bonus := n.bonus
  mix := n.mix
  Gs := n.Gs
  gs := n.gs

def segment (x y : Profile) (t : ℝ) : Profile where
  a := lerp t x.a y.a
  ell0 := lerp t x.ell0 y.ell0
  ell1 := lerp t x.ell1 y.ell1
  g0 := lerp t x.g0 y.g0
  g1 := lerp t x.g1 y.g1
  G0 := lerp t x.G0 y.G0
  G1 := lerp t x.G1 y.G1
  d0 := lerp t x.d0 y.d0
  d1 := lerp t x.d1 y.d1
  C0 := lerp t x.C0 y.C0
  C1 := lerp t x.C1 y.C1
  ds := lerp t x.ds y.ds
  sigma := lerp t x.sigma y.sigma
  ad := lerp t x.ad y.ad
  aG := lerp t x.aG y.aG
  ac := lerp t x.ac y.ac
  c := lerp t x.c y.c
  ads := lerp t x.ads y.ads
  bonus := lerp t x.bonus y.bonus
  mix := lerp t x.mix y.mix
  Gs := lerp t x.Gs y.Gs
  gs := lerp t x.gs y.gs

structure Basic (n : Profile) : Prop where
  g0_nn : 0 ≤ n.g0
  g1_nn : 0 ≤ n.g1
  G0_nn : 0 ≤ n.G0
  G1_nn : 0 ≤ n.G1
  d0_nn : 0 ≤ n.d0
  d1_nn : 0 ≤ n.d1
  C0_nn : 0 ≤ n.C0
  C1_nn : 0 ≤ n.C1
  ds_nn : 0 ≤ n.ds
  sigma_nn : 0 ≤ n.sigma
  ad_nn : 0 ≤ n.ad
  aG_nn : 0 ≤ n.aG
  ac_nn : 0 ≤ n.ac
  c_nn : 0 ≤ n.c
  ads_nn : 0 ≤ n.ads
  bonus_nn : 0 ≤ n.bonus
  mix_nn : 0 ≤ n.mix
  Gs_nn : 0 ≤ n.Gs
  gs_nn : 0 ≤ n.gs
  lower : (1:ℝ)/20000 ≤ n.a
  upper : n.a ≤ 7
  eps0 : eps ≤ n.d0
  eps1 : eps ≤ n.d1
  epss : eps ≤ n.ds
  ds_le : n.ds ≤ n.d0
  d0_le : n.d0+n.ad ≤ delta
  d1_le : n.d1 ≤ delta
  dstar_le : n.ds+n.ads ≤ delta
  aG_le : n.aG ≤ n.G0
  c_le : n.c+n.ac ≤ n.C0+n.G0
  overlap : 2*solo*rad ≤ min n.c n.C0*(cap-rad)
  gs_le : n.gs ≤ gamma
  Gs_le : n.Gs ≤ n.G1
  secondary : n.bonus^2 ≤ n.gs*n.Gs
  bonus_le : n.bonus ≤ 4*phi*J
  mix_le : n.mix ≤ n.bonus
  mix_a : n.mix ≤ delta-rho
  mix_b : n.mix ≤ delta-rho-lamR-J*L2+win
  sigma_le : n.sigma ≤ mu
  room0 : delta ≤ n.C0+n.G0
  C1_ge : Shape.zeta ≤ n.C1
  room1 : delta ≤ n.C1+n.G1
  cold_le : 2*delta ≤ n.C1+n.G1+cold
  tangent : 2*(W+(delta-beta)*L+delta*Matrix.tauMax) ≤ n.C0+n.G0
  roomSec : 2*cap*n.sigma+n.Gs ≤ n.C1+n.G1-Shape.zeta
  off0 : (delta-n.d0-n.ad)^2 ≤ n.g0*(n.G0-n.aG)
  on0 : (delta-n.d0)^2 ≤ n.g0*n.G0
  on1 : (delta-n.d1)^2 ≤ n.g1*n.G1

set_option maxHeartbeats 1500000 in
theorem basic {n : Numeric.Node} (h : Numeric.valid n = true) : Basic (profile n) := by
  simp only [Numeric.valid,Numeric.baseCheck,Numeric.crossCheck,Bool.and_eq_true,
    List.all_cons,List.all_nil,decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨g0n,g1n,G0n,G1n,d0n,d1n,C0n,C1n,dsn,sigman,adn,aGn,acn,cn,adsn,bonusn,mixn,Gsn,gsn,_⟩,
    ⟨lower,upper,eps0,eps1,epss,ds_le,d0_le,d1_le,dstar_le,aG_le,c_le,overlap,gs_le,Gs_le,secondary,bonus_le,mix_le,mix_a,mix_b,sigma_le,room0,C1_ge,room1,cold_le,tangent,roomSec⟩⟩,⟨off0,on0,on1⟩⟩,_⟩
  refine ⟨Rat.cast_nonneg.mpr g0n,Rat.cast_nonneg.mpr g1n,Rat.cast_nonneg.mpr G0n,Rat.cast_nonneg.mpr G1n,Rat.cast_nonneg.mpr d0n,Rat.cast_nonneg.mpr d1n,Rat.cast_nonneg.mpr C0n,Rat.cast_nonneg.mpr C1n,Rat.cast_nonneg.mpr dsn,Rat.cast_nonneg.mpr sigman,Rat.cast_nonneg.mpr adn,Rat.cast_nonneg.mpr aGn,Rat.cast_nonneg.mpr acn,Rat.cast_nonneg.mpr cn,Rat.cast_nonneg.mpr adsn,Rat.cast_nonneg.mpr bonusn,Rat.cast_nonneg.mpr mixn,Rat.cast_nonneg.mpr Gsn,Rat.cast_nonneg.mpr gsn,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa [profile,Numeric.low] using (Rat.cast_le (K:=ℝ)).mpr lower
  · simpa [profile,Numeric.high] using (Rat.cast_le (K:=ℝ)).mpr upper
  · simpa [profile] using (Rat.cast_le (K:=ℝ)).mpr eps0
  · simpa [profile] using (Rat.cast_le (K:=ℝ)).mpr eps1
  · simpa [profile] using (Rat.cast_le (K:=ℝ)).mpr epss
  · simpa [profile] using (Rat.cast_le (K:=ℝ)).mpr ds_le
  · simpa [profile] using (Rat.cast_le (K:=ℝ)).mpr d0_le
  · simpa [profile] using (Rat.cast_le (K:=ℝ)).mpr d1_le
  · simpa [profile] using (Rat.cast_le (K:=ℝ)).mpr dstar_le
  · simpa [profile] using (Rat.cast_le (K:=ℝ)).mpr aG_le
  · simpa [profile] using (Rat.cast_le (K:=ℝ)).mpr c_le
  · simpa [profile] using (Rat.cast_le (K:=ℝ)).mpr overlap
  · simpa [profile] using (Rat.cast_le (K:=ℝ)).mpr gs_le
  · simpa [profile] using (Rat.cast_le (K:=ℝ)).mpr Gs_le
  · simpa [profile] using (Rat.cast_le (K:=ℝ)).mpr secondary
  · simpa [profile] using (Rat.cast_le (K:=ℝ)).mpr bonus_le
  · simpa [profile] using (Rat.cast_le (K:=ℝ)).mpr mix_le
  · simpa [profile] using (Rat.cast_le (K:=ℝ)).mpr mix_a
  · simpa [profile] using (Rat.cast_le (K:=ℝ)).mpr mix_b
  · simpa [profile] using (Rat.cast_le (K:=ℝ)).mpr sigma_le
  · simpa [profile] using (Rat.cast_le (K:=ℝ)).mpr room0
  · simpa [profile] using (Rat.cast_le (K:=ℝ)).mpr C1_ge
  · simpa [profile] using (Rat.cast_le (K:=ℝ)).mpr room1
  · simpa [profile] using (Rat.cast_le (K:=ℝ)).mpr cold_le
  · simpa [profile] using (Rat.cast_le (K:=ℝ)).mpr tangent
  · simpa [profile] using (Rat.cast_le (K:=ℝ)).mpr roomSec
  · simpa [profile] using (Rat.cast_le (K:=ℝ)).mpr off0
  · simpa [profile] using (Rat.cast_le (K:=ℝ)).mpr on0
  · simpa [profile] using (Rat.cast_le (K:=ℝ)).mpr on1

end
end Aloha.Pricing
