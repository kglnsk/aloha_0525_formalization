import BirthPanels

/-! The 22 inequalities for a fixed choice of the lower bound on
the birth term. The six cases in the first part of (I) and the two
extreme cases in its second part share these inequalities. -/
namespace Aloha.TestProof
open Aloha.Tests Bern Bern.Expr Numeric
noncomputable section

def residual (g : Panel) (e : Expr) := one g e+c g*num (solo+eta)
def dead (g : Panel) (e : Expr) := one g e-num (beta/2)*b g-num eta+num psi
def zb (g : Panel) := field g Node.aG*(1-ratio)
def zc (g : Panel) := field g Node.aG*ratio
def many (g : Panel) (e : Expr) := one g e+(field g Node.G0-zb g-num beta)*b g/(2:Rat)-num eta
def baseI (g : Panel) (e : Expr) :=
  many g e+c g*((field g Node.G0-zb g)/(2:Rat)+num eta)-zc g*(b g+num (2*angle-angle^2)*c g)/(4:Rat)
def reduced (g : Panel) (e : Expr) := baseI g e+c g*(num (delta-rho)-field g Node.mix-field g Node.sigma*b g)
def Z (g : Panel) := 2*(num (delta+eta)-field g Node.bonus)+(field g Node.G0-zb g)/(2:Rat)-h g-num psi-
    (if short g then 4 else 2)*field g Node.sigma*b g
def inner (g : Panel) :=
  Z g-c g*(field g Node.sigma+(h g-allot g)/(2:Rat))-zc g/(4:Rat)-
    h g*(c g)^2*(num (7/64)+c g/(96:Rat))
def outer (g : Panel) :=
  Z g-c g*(h g-B g-field g Node.G1/(2:Rat))-h g*(c g)^2*(num (89/192)+num (53/384)*c g)
def comb (g : Panel) (u z : Expr) := b g*u+(c g)^2*z/(4:Rat)

structure Branches (g : Panel) (t v : ℝ) (e : Expr) : Prop where
  hit : ∀ d ∈ hits g, OK t v (one g e+field g Node.gs+c g*(field g Node.d1+num eta)+d)
  before : OK t v (residual g e)
  after : OK t v (b g*residual g e+num solo*(b g-num rad))
  past1 : OK t v (dead g e+c g*num (delta-beta+eta+gamma))
  past2 : OK t v (dead g e+c g*num lamR)
  past3 : OK t v (dead g e+c g*(a g*field g Node.G1/(2:Rat)+num (lamR-win)))
  pi1 : OK t v (one g e+field g Node.gs+c g*(num mu*(num L-b g)+num eta))
  out1 : OK t v (many g e+c g*(num mu*(num L-b g)+a g*field g Node.G1/(2:Rat)+zc g*num (angle^2/4)))
  pi2 : OK t v (one g e+field g Node.gs+c g*(num (mu*(L-y0))+num eta))
  out2 : OK t v (many g e+c g*(num (mu*(L-y0))+a g*field g Node.G1/(2:Rat)+zc g*num (angle^2/4)))
  basic : OK t v (baseI g e)
  red : OK t v (reduced g e)
  i0 : OK t v (comb g (baseI g e) (inner g))
  i1 : OK t v (comb g (reduced g e) (inner g))
  o0 : OK t v (comb g (baseI g e) (outer g))
  o1 : OK t v (comb g (reduced g e) (outer g))

theorem Selected.cases {g : Panel} {t v w : ℝ} {e : Expr} (p : Selected g t w v e) :
    Branches g t v e := by
  have H := p.signs
  simp only [All,byBirth,List.forall_mem_append,List.forall_mem_map,List.forall_mem_cons] at H
  obtain ⟨⟨⟨⟨s,⟨b,a,p1,p2,p3,_⟩⟩,⟨pi1,o1,_⟩⟩,⟨pi2,o2,_⟩⟩,⟨c,d,i,j,k,l,_⟩⟩ := H
  exact ⟨s,b,a,p1,p2,p3,pi1,o1,pi2,o2,c,d,i,j,k,l⟩

end
end Aloha.TestProof
