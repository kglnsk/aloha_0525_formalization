import GainFormula
import LogConstants
import GraphPrices
import TwoClasses
import OldCollision

/-! Exact real-valued scalar tests. The series are indexed by k=n−2.
At b=0 real division by zero in Lean gives the stipulated limiting value. -/
namespace Aloha.Scalar
open Price Pricing Shape
noncomputable section

def budget (a : ℝ) (n : Profile) :=
  M-omegaP*(Real.log (Normal.Z a n.ell0 n.ell1 (Normal.clock a))+Normal.payment a)
def g0 (a h : ℝ) (n : Profile) := alpha*a-omegaP*n.ell0-h-omegaP*Normal.payment a
def g1 (a h : ℝ) (n : Profile) :=
  1+omegaP*Normal.kappa+alpha*(a-1)-omegaP*n.ell1-h-omegaP*Normal.payment a

def hn (a h : ℝ) (n : ℕ) := h - if n=3 then initial a else 0
def geometric (v : ℝ) (n : ℕ) := ∑ i ∈ Finset.range n, v^i
def freeTerm (a h : ℝ) (k : ℕ) := hn a h (k+2)*a^(k+2)/(k+2).factorial
def essentialTerm (a h v : ℝ) (k : ℕ) :=
  hn a h (k+2)*a^(k+1)/(k+2).factorial * geometric v (k+2)

def birth (a : ℝ) := delta*(min a cap)^2
def birthShare (b : ℝ) := birth b/(2*b)

def Pi (b : ℝ) := mu*(L-min b y0)
def dotG (a : ℝ) (n : Profile) := n.aG/a
def extra (a : ℝ) (n : Profile) := if a ≤ 13/20 then n.sigma else 0

def Y0 (a b : ℝ) (n : Profile) :=
  (n.G0-dotG a n*b)/2+eta+max (delta-rho-n.mix-n.sigma*b) 0
def Y1 (a b : ℝ) (n : Profile) := a*n.G1/2+Pi b
def Ypast (a : ℝ) (n : Profile) :=
  max (delta-beta+eta+gamma) (max lamR (a*n.G1/2+lamR-win))

def F0 (n : Profile) := n.C0+n.G0
def F1 (n : Profile) := n.C1+n.G1+cold
def F1p (n : Profile) := n.C1+n.G1+cfree

def freeScore (a h : ℝ) (n : Profile) :=
  g0 a h n + a*g1 a h n + n.g0 + a*n.g1 - birth a/2 - ∑' k, freeTerm a h k

def I0 (a b h : ℝ) (n : Profile) :=
  g1 a h n - omegaP*Normal.gain a (a-b) - beta*b/2 - birthShare b -
    ∑' k, essentialTerm a h ((a-b)/a) k

def I (a b h : ℝ) (n : Profile) :=
  I0 a b h n+(n.G0-dotG a n*b-beta)*b/2-eta

def Iin (a b h : ℝ) (n : Profile) := TwoClasses.Iin (I a b h n) (Y0 a b n) (dotG a n) b (a-b)
def Iout (a b h : ℝ) (n : Profile) := TwoClasses.Iout (I a b h n) (Y1 a b n) (dotG a n) (a-b)
def Z2 (a b h : ℝ) (n : Profile) :=
  2*(delta+eta-n.bonus)-psi+(n.G0-dotG a n*b)/2-h-2*(n.sigma+extra a n)*b
def Zin (a b h : ℝ) (n : Profile) :=
  TwoClasses.Zin (Z2 a b h n) n.sigma (dotG a n) h (initial a) (a-b)
def Zout (a b h : ℝ) (n : Profile) :=
  TwoClasses.Zout (Z2 a b h n) h (upper a) n.G1 (a-b)

structure Mixed (a b h : ℝ) (n : Profile) : Prop where
  hit : I0 a b h n + n.gs + hit0 a n b + (a-b)*(n.d1+eta) ≤ 0
  solo : I0 a b h n + survivorRate b + (a-b)*(Price.solo+eta) ≤ 0
  deposit : I0 a b h n + n.gs + (a-b)*(Pi b+eta) ≤ 0
  past : I0 a b h n + psi-eta-beta*b/2+(a-b)*Ypast a n ≤ 0
  outside : Iout a b h n ≤ 0
  inside : Iin a b h n ≤ 0
  both : b*Iin a b h n+(a-b)^2/4*max (Zin a b h n) (Zout a b h n) ≤ 0

structure Prices (a h : ℝ) (n : Profile) : Prop where
  verified : Certified n
  slope0 : Slope n.C0 (F0 n) (n.ad/a)
  slopeS : Slope n.c (F0 n) (n.ads/a)
  special : n.bonus + (cap+a)*n.sigma ≤ zeta
  cap1 : upper a + n.G1/2 ≤ h
  cap2 : beta + n.G1 ≤ h
  cap3 : 2*(delta+eta)-psi-2*J ≤ h
  cap4 : a*n.G1+2*lamR ≤ h
  cap5 : delta+eta+a*n.G1/2+lamR ≤ h
  enhanced : W ≤ delta-n.sigma*a-n.bonus
  core : beta+3*n.G1/2 ≤ h*(1+9/20*min a 1)
  short : extra a n*a+n.mix ≤ delta-rho
  triple : F1p n + cfree ≤ 2*h
  old : F1 n ≤ h*Volume.polynomial a
  exp : ∀ s, 0 ≤ s → s ≤ a →
    F0 n+(a-s)*upper a/3+s*F1p n ≤ h*Real.exp ((a+2*s)/3)

structure Tests (a : ℝ) (n : Profile) : Prop where
  prices : Prices a (budget a n) n
  free : freeScore a (budget a n) n ≤ 0
  mixed : ∀ b, 0 ≤ b → b ≤ a → Mixed a b (budget a n) n

theorem upper_nn (a : ℝ) : 0 ≤ upper a :=
  betaPos.le.trans ((initial_range a).1.trans (initial_range a).2)

theorem Prices.nonneg {a h : ℝ} {n : Profile} (p : Prices a h n) : 0 ≤ h :=
  (add_nonneg betaPos.le p.verified.basic.G1_nn).trans p.cap2

theorem Prices.hn_nonneg {a h : ℝ} {n : Profile} (p : Prices a h n) (k : ℕ) :
    0 ≤ hn a h k := by
  apply sub_nonneg.mpr
  split
  · have := p.verified.basic.G1_nn
    linarith [(initial_range a).2,p.cap1]
  · exact p.nonneg

end
end Aloha.Scalar
