import Matrices
import NodesBase

/-! Exact embedding of the rational verifier into the real-valued price system. -/
namespace Aloha.Numeric
noncomputable section

@[simp] theorem cast_bound : (bound : ℝ) = Price.M := by norm_num [bound,Price.M]
@[simp] theorem cast_delta : (delta : ℝ) = Price.delta := by
  norm_num [delta,Price.delta]
@[simp] theorem cast_eps : (eps : ℝ) = Price.eps := by
  norm_num [eps,Price.eps]
@[simp] theorem cast_beta : (beta : ℝ) = Price.beta := by
  norm_num [beta,Price.beta]
@[simp] theorem cast_phi : (phi : ℝ) = Price.phi := by
  norm_num [phi,Price.phi]
@[simp] theorem cast_J : (J : ℝ) = Price.J := by
  norm_num [J,Price.J,Price.xi]
@[simp] theorem cast_nu : (nu : ℝ) = Price.nu := by
  norm_num [nu,Price.nu]
@[simp] theorem cast_mu : (mu : ℝ) = Price.mu := by
  norm_num [mu,Price.mu]
@[simp] theorem cast_rho : (rho : ℝ) = Price.rho := by
  norm_num [rho,Price.rho]
@[simp] theorem cast_eta : (eta : ℝ) = Price.eta := by
  norm_num [eta,Price.eta]
@[simp] theorem cast_psi : (psi : ℝ) = Price.psi := by
  norm_num [psi,Price.psi]
@[simp] theorem cast_rad : (rad : ℝ) = Price.rad := by
  norm_num [rad,Price.rad]
@[simp] theorem cast_solo : (solo : ℝ) = Price.solo := by
  norm_num [solo,Price.solo]
@[simp] theorem cast_cap : (cap : ℝ) = Price.cap := by
  norm_num [cap,Price.cap]
@[simp] theorem cast_L : (L : ℝ) = Price.L := by
  norm_num [L,Price.L]
@[simp] theorem cast_L2 : (L2 : ℝ) = Price.L2 := by
  norm_num [L2,Price.L2]
@[simp] theorem cast_y0 : (y0 : ℝ) = Price.y0 := by
  norm_num [y0,Price.y0]
@[simp] theorem cast_gamma : (gamma : ℝ) = Price.gamma := by
  norm_num [gamma,Price.gamma]
@[simp] theorem cast_lamR : (lamR : ℝ) = Price.lamR := by
  norm_num [lamR,Price.lamR]
@[simp] theorem cast_W : (W : ℝ) = Price.W := by
  norm_num [W,Price.W]
@[simp] theorem cast_win : (win : ℝ) = Price.win := by
  norm_num [win,Price.win]
@[simp] theorem cast_cold : (cold : ℝ) = Price.cold := by
  norm_num [cold,Price.cold]
@[simp] theorem cast_cfree : (cfree : ℝ) = Price.cfree := by
  norm_num [cfree,Price.cfree]
@[simp] theorem cast_alpha : (alpha : ℝ) = Price.alpha := by
  norm_num [alpha,Price.alpha]
@[simp] theorem cast_omegaP : (omegaP : ℝ) = Price.omegaP := by
  norm_num [omegaP,Price.omegaP]
@[simp] theorem cast_lam : (lam : ℝ) = Price.lam := by
  norm_num [lam,Price.lam]
@[simp] theorem cast_angle : (angle : ℝ) = Price.angle := by
  norm_num [angle,Price.angle]
@[simp] theorem cast_zeta : (zeta : ℝ) = Shape.zeta := by simp [zeta,Shape.zeta]

theorem castIf (p : Prop) [Decidable p] (x y : ℚ) :
    (↑(if p then x else y) : ℝ) = if p then ↑x else ↑y := by split <;> rfl

@[simp] theorem cast_tilt (q : ℚ) : (tilt q : ℝ) = Matrix.tilt q := by
  by_cases z : q = 0 <;> simp [tilt,Matrix.tilt,Shape.tau,Matrix.center,z]

@[simp] theorem cast_piT (q : ℚ) : (piT q : ℝ) = Matrix.tangentP q := by
  by_cases z : q = 0
  · simp [piT,Matrix.tangentP,z]
  simp [piT,Matrix.tangentP,Shape.piT,Shape.Phi,Matrix.tilt,Matrix.center,z]

@[simp] theorem cast_tauMax : (tauMax : ℝ) = Matrix.tauMax := by
  norm_num [tauMax,Matrix.tilt,Matrix.tauMax,Matrix.center]

end
end Aloha.Numeric
