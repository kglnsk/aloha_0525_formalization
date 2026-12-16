import NormalCore
import ExpMoments

namespace Aloha.Normal
open Real MeasureTheory Finset
noncomputable section

def gain (a c : ℝ) :=
  (693/1000)*c*(∫ u in (0:ℝ)..clock a, exp (-(15/10+c)*u))

theorem gain_nn {a c : ℝ} (cn : 0 ≤ c) : 0 ≤ gain a c :=
  mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg (clock_nn _) (fun _ _ => (exp_pos _).le))

end
end Aloha.Normal
