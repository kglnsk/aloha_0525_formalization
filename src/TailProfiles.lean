import ScalarModel
import CertifiedPrices
namespace Aloha.Tail
open Price Pricing Scalar
noncomputable section

def smallRow := profile Numeric.tiny
def bigRow := profile Numeric.large
def bigH := M-omegaP*(6475/10000)

theorem smallOK : Certified smallRow := certifyNode Numeric.tinyValid
theorem bigOK : Certified bigRow := certifyNode Numeric.largeValid

@[simp] theorem smallRow_a : smallRow.a = 1/20000 := by
  norm_num [smallRow,profile,Numeric.tiny,Numeric.low]
@[simp] theorem smallRow_ell0 : smallRow.ell0 = 0 := by
  norm_num [smallRow,profile,Numeric.tiny]
@[simp] theorem smallRow_ell1 : smallRow.ell1 = 0 := by
  norm_num [smallRow,profile,Numeric.tiny]
@[simp] theorem smallRow_g0 : smallRow.g0 = (delta-11/1000)^2/(112/1000) := by
  norm_num [smallRow,profile,Numeric.tiny]
@[simp] theorem smallRow_g1 : smallRow.g1 = 1 := by
  norm_num [smallRow,profile,Numeric.tiny]
@[simp] theorem smallRow_G0 : smallRow.G0 = 112/1000 := by
  norm_num [smallRow,profile,Numeric.tiny]
@[simp] theorem smallRow_G1 : smallRow.G1 = 205/1000 := by
  norm_num [smallRow,profile,Numeric.tiny]
@[simp] theorem smallRow_d0 : smallRow.d0 = 11/1000 := by
  norm_num [smallRow,profile,Numeric.tiny]
@[simp] theorem smallRow_d1 : smallRow.d1 = 11/1000 := by
  norm_num [smallRow,profile,Numeric.tiny]
@[simp] theorem smallRow_C0 : smallRow.C0 = M-112/1000 := by
  norm_num [smallRow,profile,Numeric.tiny]
@[simp] theorem smallRow_C1 : smallRow.C1 = M-205/1000-cfree := by
  norm_num [smallRow,profile,Numeric.tiny]
@[simp] theorem smallRow_ds : smallRow.ds = 11/1000 := by
  norm_num [smallRow,profile,Numeric.tiny]
@[simp] theorem smallRow_sigma : smallRow.sigma = 0 := by
  norm_num [smallRow,profile,Numeric.tiny]
@[simp] theorem smallRow_ad : smallRow.ad = 0 := by
  norm_num [smallRow,profile,Numeric.tiny]
@[simp] theorem smallRow_aG : smallRow.aG = 0 := by
  norm_num [smallRow,profile,Numeric.tiny]
@[simp] theorem smallRow_ac : smallRow.ac = 0 := by
  norm_num [smallRow,profile,Numeric.tiny]
@[simp] theorem smallRow_c : smallRow.c = 14/100 := by
  norm_num [smallRow,profile,Numeric.tiny]
@[simp] theorem smallRow_ads : smallRow.ads = 0 := by
  norm_num [smallRow,profile,Numeric.tiny]
@[simp] theorem smallRow_bonus : smallRow.bonus = 19/1000 := by
  norm_num [smallRow,profile,Numeric.tiny]
@[simp] theorem smallRow_mix : smallRow.mix = 0 := by
  norm_num [smallRow,profile,Numeric.tiny]
@[simp] theorem smallRow_Gs : smallRow.Gs = 19/100 := by
  norm_num [smallRow,profile,Numeric.tiny]
@[simp] theorem smallRow_gs : smallRow.gs = gamma := by
  norm_num [smallRow,profile,Numeric.tiny]

@[simp] theorem bigRow_a : bigRow.a = 7 := by
  norm_num [bigRow,profile,Numeric.large,Numeric.high]
@[simp] theorem bigRow_ell0 : bigRow.ell0 = 0 := by
  norm_num [bigRow,profile,Numeric.large]
@[simp] theorem bigRow_ell1 : bigRow.ell1 = 0 := by
  norm_num [bigRow,profile,Numeric.large]
@[simp] theorem bigRow_g0 : bigRow.g0 = 0 := by
  norm_num [bigRow,profile,Numeric.large]
@[simp] theorem bigRow_g1 : bigRow.g1 = 0 := by
  norm_num [bigRow,profile,Numeric.large]
@[simp] theorem bigRow_G0 : bigRow.G0 = 0 := by
  norm_num [bigRow,profile,Numeric.large]
@[simp] theorem bigRow_G1 : bigRow.G1 = 0 := by
  norm_num [bigRow,profile,Numeric.large]
@[simp] theorem bigRow_d0 : bigRow.d0 = delta := by
  norm_num [bigRow,profile,Numeric.large]
@[simp] theorem bigRow_d1 : bigRow.d1 = delta := by
  norm_num [bigRow,profile,Numeric.large]
@[simp] theorem bigRow_C0 : bigRow.C0 = 53/100 := by
  norm_num [bigRow,profile,Numeric.large]
@[simp] theorem bigRow_C1 : bigRow.C1 = 2*delta-cold := by
  norm_num [bigRow,profile,Numeric.large]
@[simp] theorem bigRow_ds : bigRow.ds = delta := by
  norm_num [bigRow,profile,Numeric.large]
@[simp] theorem bigRow_sigma : bigRow.sigma = 0 := by
  norm_num [bigRow,profile,Numeric.large]
@[simp] theorem bigRow_ad : bigRow.ad = 0 := by
  norm_num [bigRow,profile,Numeric.large]
@[simp] theorem bigRow_aG : bigRow.aG = 0 := by
  norm_num [bigRow,profile,Numeric.large]
@[simp] theorem bigRow_ac : bigRow.ac = 0 := by
  norm_num [bigRow,profile,Numeric.large]
@[simp] theorem bigRow_c : bigRow.c = 2/10 := by
  norm_num [bigRow,profile,Numeric.large]
@[simp] theorem bigRow_ads : bigRow.ads = 0 := by
  norm_num [bigRow,profile,Numeric.large]
@[simp] theorem bigRow_bonus : bigRow.bonus = 0 := by
  norm_num [bigRow,profile,Numeric.large]
@[simp] theorem bigRow_mix : bigRow.mix = 0 := by
  norm_num [bigRow,profile,Numeric.large]
@[simp] theorem bigRow_Gs : bigRow.Gs = 0 := by
  norm_num [bigRow,profile,Numeric.large]
@[simp] theorem bigRow_gs : bigRow.gs = 0 := by
  norm_num [bigRow,profile,Numeric.large]

theorem noClockZ {a : ℝ} (p : Normal.clock a = 0) : Normal.Z a 0 0 (Normal.clock a) = 1 := by
  simp [Normal.Z,Normal.first,Normal.second,Normal.third,Normal.chance,p]

theorem smallH {a : ℝ} (p : a ≤ 1/20000) : budget a smallRow = M := by
  have t : Normal.clock a = 0 := by
    rw [Normal.clock,if_neg (by intro h; linarith [h.1]),
      if_neg (by intro h; linarith [h.1]),if_neg (by intro h; linarith [h.1])]
  have q : Normal.payment a = 0 := by
    rw [Normal.payment,min_eq_right (by linarith : a ≤ 43/10),
      max_eq_left (by linarith : a-15/10 ≤ 0),mul_zero]
  rw [budget,smallRow_ell0,smallRow_ell1,noClockZ t,q,Real.log_one,add_zero,mul_zero,sub_zero]

theorem largeH {a : ℝ} (p : 7 ≤ a) : budget a bigRow = bigH := by
  have t : Normal.clock a = 0 := by
    rw [Normal.clock,if_neg (by intro h; linarith [h.2]),
      if_neg (by intro h; linarith [h.2]),if_neg (by intro h; linarith [h.2])]
  have q : Normal.payment a = 6475/10000 := by
    rw [Normal.payment,min_eq_left (by linarith : 43/10 ≤ a)]
    norm_num
  rw [budget,bigRow_ell0,bigRow_ell1,noClockZ t,q,Real.log_one,zero_add,bigH]

theorem positiveBig : 0 < bigH := by norm_num [bigH,M,omegaP]
theorem positiveM : 0 < M := by norm_num [M]

theorem upperLimit (a : ℝ) : upper a ≤ beta+mu+nu := by
  unfold upper
  split
  · exact le_rfl
  · linarith [nupos]

end
end Aloha.Tail
