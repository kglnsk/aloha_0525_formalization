import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact parameters from the 21/40 certificate. All numeric literals
denote rational values in ℝ. In the certificate β* = β. -/
namespace Aloha.Price
noncomputable section

def M : ℝ := 21/40
def alpha : ℝ := 590099/1000000
def omegaP : ℝ := 279078/10000000
def lam : ℝ := 13/2
def delta : ℝ := 24671/100000
def eps : ℝ := 9478/1000000
def rho : ℝ := 18936/100000
def beta : ℝ := 156812/1000000
def eta : ℝ := 978/100000
def psi : ℝ := 814/100000
def cap : ℝ := 1535/1000
def xi : ℝ := 14/100
def phi : ℝ := 77/100
def mu : ℝ := 49822/1000000
def L : ℝ := 1376/1000
def y0 : ℝ := 8/10
def L2 : ℝ := 1515/1000
def solo : ℝ := 6973/100000
def rad : ℝ := 535/1000
def angle : ℝ := 4/5
def gamma : ℝ := 2/1000

def J : ℝ := xi * delta / 2
def nu : ℝ := 2 * phi * J
def beta' : ℝ := beta - 2*J
def win : ℝ := beta - (4 + 2*phi)*J
def lamR : ℝ := mu*L
def W : ℝ := lamR + nu*L2
def cold : ℝ := 8/3*J
def cfree : ℝ := (8/3 + 2*phi)*J

def amount (n : ℕ) : ℝ := n * (J / 300)
def f (a : ℝ) : ℝ := if a ≤ L then 1 else (L-y0)/(a-y0)
def f2 (a : ℝ) : ℝ := if a ≤ L2 then 1 else L2/a
def initial (a : ℝ) : ℝ := beta + mu*(1-f a) + nu*(1-f2 a)
def upper (a : ℝ) : ℝ := beta + mu + if L2 < a then nu else 0
def bonus (n : ℕ) : ℝ := amount (min (300*n) 462)

theorem Jpos : 0 < J := by norm_num [J,xi,delta]
theorem nupos : 0 < nu := by norm_num [nu,phi,J,xi,delta]
theorem mupos : 0 < mu := by norm_num [mu]
theorem gammapos : 0 < gamma := by norm_num [gamma]
theorem betaPos : 0 < beta := by norm_num [beta]
theorem rhoJ : rho + J ≤ beta + mu := by norm_num [rho,J,xi,delta,beta,mu]

theorem f_range (a : ℝ) : 0 ≤ f a ∧ f a ≤ 1 := by
  unfold f
  split
  · norm_num
  · rename_i h
    have := (show y0 < L by norm_num [y0,L])
    have b : 0 < a-y0 := by linarith
    exact ⟨div_nonneg (by linarith) b.le,(div_le_one b).mpr (by linarith)⟩

theorem f2_range (a : ℝ) : 0 ≤ f2 a ∧ f2 a ≤ 1 := by
  unfold f2
  split
  · norm_num
  · rename_i h
    have a0 := (show 0 < L2 by norm_num [L2])
    have b : 0 < a := by linarith
    exact ⟨div_nonneg a0.le b.le,(div_le_one b).mpr (by linarith)⟩

theorem initial_range (a : ℝ) : beta ≤ initial a ∧ initial a ≤ upper a := by
  obtain ⟨f0,f1⟩ := f_range a
  obtain ⟨g0,g1⟩ := f2_range a
  have pm := mupos
  have pn := nupos
  unfold initial upper
  constructor
  · have := mul_nonneg pm.le (sub_nonneg.mpr f1)
    have := mul_nonneg pn.le (sub_nonneg.mpr g1)
    linarith
  · have := mul_nonneg pm.le f0
    have := mul_nonneg pn.le g0
    split
    · linarith
    · rename_i h
      rw [f2,if_pos (le_of_not_gt h)]
      linarith

theorem amount_mono {m n : ℕ} (h : m ≤ n) : amount m ≤ amount n := by
  have := Jpos
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)

@[simp] theorem amount_zero : amount 0 = 0 := by simp [amount]
@[simp] theorem amount_add (m n : ℕ) : amount (m+n) = amount m + amount n := by
  simp [amount,add_mul]
theorem amount_300 : amount 300 = J := by norm_num [amount]; ring
theorem amount_462 : amount 462 = nu := by norm_num [amount,nu,phi]; ring

theorem bonus_id (n : ℕ) : bonus n = J * min (n : ℝ) (2*phi) := by
  have jp := Jpos
  unfold bonus amount
  rw [Nat.cast_min,Nat.cast_mul,mul_min_of_nonneg _ _ jp.le,
    min_mul_of_nonneg _ _ (by positivity : 0 ≤ J / 300)]
  congr 1 <;> norm_num [phi] <;> ring

theorem bonus_range (n : ℕ) : 0 ≤ bonus n ∧ bonus n ≤ nu := by
  exact ⟨amount_zero ▸ amount_mono (Nat.zero_le (min (300*n) 462)),
    (amount_mono (min_le_right _ _)).trans_eq amount_462⟩

/-- Fixed inequalities between rational parameters. Conditions involving variable prices are
separate. No tolerance or floating point operations. -/
theorem fixedPrices :
    (6+4*phi)*J ≤ beta ∧ beta ≤ rho ∧ rho ≤ delta ∧ rho+J ≤ beta+mu ∧
    beta+mu+nu ≤ 2*delta ∧ (4+4*phi)*J+gamma ≤ beta ∧
    (4+6*phi)*J+gamma ≤ beta ∧ gamma ≤ 2*J ∧
    W ≤ delta-2*J ∧ W ≤ 2*win ∧ 0 < psi ∧ psi ≤ eta ∧
    lamR+J*L2-win ≤ mu*y0 ∧ solo ≤ beta*rad ∧ solo ≤ delta-(4+2*phi)*J ∧
    73*M ≤ 1080*beta' ∧ cfree ≤ beta := by
  norm_num [J,xi,delta,phi,beta,rho,mu,nu,gamma,W,lamR,L,L2,win,psi,eta,y0,solo,rad,
    M,beta',cfree]

theorem allocations :
    amount 800 = cold ∧ amount 1262 = cfree ∧ amount 600 = 2*J ∧
    amount 762 = (1+2*phi)*J ∧ amount 2124 = (4+4*phi)*J ∧
    amount 1662 = (4+2*phi)*J ∧ amount 2724 = (6+4*phi)*J :=
  by norm_num [amount,J,cold,cfree,xi,delta,phi]

theorem fixedSlack :
    beta - amount 2724 = 3124/1000000000 ∧
    beta + mu - (rho + J) = 43/10000000 :=
  by norm_num [beta,amount,J,mu,rho,delta,xi]

/-- Cover a discounted D from a proposal. At most the extra actually
justified by prior partners is requested. -/
theorem discountedCover {a e : ℝ} (en : e ≤ nu) :
    rho + J + e ≤ initial a + (mu * f a + e * f2 a) := by
  have := mul_nonneg (sub_nonneg.mpr en) (sub_nonneg.mpr (f2_range a).2)
  unfold initial
  linarith [rhoJ]

#print axioms fixedPrices
#print axioms allocations
#print axioms fixedSlack
#print axioms discountedCover
end
end Aloha.Price
