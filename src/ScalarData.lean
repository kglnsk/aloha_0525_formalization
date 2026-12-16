import BernProgram
import PanelData

/-! Exact polynomial inequalities, before Bernstein conversion.
The first coordinate is the position on the length panel, the second is
v=c/a. Every constant is a rational. No power coefficient is rounded. -/
namespace Aloha.Tests
open Numeric Bern Bern.Expr ExpBox

def fact : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*fact n

abbrev Panel := Row × Row
def left (g : Panel) := g.1.n.a
def right (g : Panel) := g.2.n.a
def center (g : Panel) := mid (left g) (right g)
def field (g : Panel) (fn : Node → Rat) := affine (fn g.1.n) (fn g.2.n)
def a (g : Panel) := field g Node.a
def b (g : Panel) := a g*(1-ratio)
def c (g : Panel) := a g*ratio
def h (g : Panel) :=
  affine (budget (left g) (right g) g.1) (budget (left g) (right g) g.2)
def clear (g : Panel) := h g + num omegaP * affine (tax (left g)) (tax (right g))
def F0 (g : Panel) := field g Node.C0 + field g Node.G0
def F1 (g : Panel) := field g Node.C1 + field g Node.G1 + num cold
def B (g : Panel) := num (feeMax (right g))

def anchor (g : Panel) (n : Nat) :=
  if center g - n*(center g-left g) < (0:Rat) then left g else center g
def tangent (g : Panel) (n : Nat) :=
  let z := anchor g n
  num (z^n) * (1 + num (n/z) * (a g-num z))

def allot (g : Panel) :=
  let m := center g
  let d := a g - num m
  num beta +
  (if L ≤ left g then num mu * (num ((m-L)/(m-y0)) + d*num ((L-y0)/(m-y0)^2)) else 0) +
  (if L2 ≤ left g then num nu * (num (1-L2/m) + d*num (L2/m^2)) else 0)

def step (g : Panel) := affine (stepAt (left g)) (stepAt (right g))
def stepMid (g : Panel) := (stepAt (left g)+stepAt (right g))/2
def expStep (g : Panel) := num (lower (stepMid g))*(1+step g-num (stepMid g))

def gammaTerm (g : Panel) (i : Nat) :=
  (h g - (if i=3 then allot g else 0))/(fact i:Rat)

def p (g : Panel) := num alpha*a g-num omegaP*field g Node.ell0-clear g
def q (g : Panel) := num base + num alpha*(a g-1)-num omegaP*field g Node.ell1-clear g

def coefficient (x T : Rat) (j : Nat) : Rat :=
  let z := x*T
  (1-upper (-z)*((List.range (j+1)).map (fun i => z^i/(fact i:Rat))).sum)/x^(j+1)

def gain (g : Panel) :=
  let r := right g
  let T := duty (left g) r
  num bits * c g *
    ((List.range 5).map (fun j => (num r-c g)^j * num (coefficient (15/10+r) T j))).sum

def powers (n : Nat) := ((List.range n).map (fun i => ratio^i)).sum
def freeSum (g : Panel) := ((List.range 17).map (fun k =>
    gammaTerm g (k+2)*tangent g (k+2))).sum
def mixedSum (g : Panel) := ((List.range 17).map (fun k =>
    gammaTerm g (k+2)*tangent g (k+1)*powers (k+2))).sum

def free (g : Panel) :=
  p g + a g*q g + field g Node.g0 + a g*field g Node.g1 -
    num (delta/2)*(if right g ≤ cap then (a g)^2 else num (cap^2)) - freeSum g

def essential (g : Panel) :=
  q g-num (beta/2)*b g-num omegaP*gain g-mixedSum g

def short (g : Panel) := decide (right g ≤ send)

def slopes (g : Panel) (v d : Expr) : List Expr :=
  [num (2*rad)*d-a g*v, num (2*cap)*d-a g*(v+num (2*solo*rad/cap)),num (2*cap)*d-a g*F0 g]

def controls (g : Panel) : List Expr :=
  let G := field g Node.G1
  let S := field g Node.bonus
  let k := field g Node.sigma
  let u := step g
  let z := expStep g
  [allot g-h g,
    a g*G+num (2*lamR)-h g,
    a g*G/(2:Rat)+num (lamR+delta+eta)-h g,
    k*a g+num W+S-num delta,
    k*(num cap+a g)+S-num zeta,
    num beta+num (3/2)*G-h g*(1+num (9/20)*affine (min (left g) 1) (min (right g) 1)),
    F1 g-h g*(1+a g/(3:Rat)+tangent g 2/(12:Rat)+tangent g 3/(72:Rat)),
    field g Node.C1+G+num (2*cfree)-2*h g,
    F0 g+a g*B g/(3:Rat)-h g*z*(1-u+a g/(3:Rat)),
    F0 g+a g*(F1 g+num nu)-h g*z*(1-u+a g)] ++
  slopes g (field g Node.C0) (field g Node.ad) ++
  slopes g (field g Node.c) (field g Node.ads) ++
  (if short g then [a g*k+num rho+field g Node.mix-num delta] else [])

def discount (g : Panel) (d cv : Expr) : List Expr :=
  let rate := b g*(1+b g/cap)/(2*cap)
  let rebate := num solo*(1-num (rad/cap)*(1+b g/cap))
  [d-cv*b g/(2*rad),d-cv*rate-rebate,d-F0 g*b g/(2*cap)-num (solo*(1-rad/cap))]

def hits (g : Panel) : List Expr :=
  let t := 1-ratio
  0 :: (discount g (field g Node.d0+field g Node.ad*t) (field g Node.C0) ++
    discount g (field g Node.ds+field g Node.ads*t) (field g Node.c+field g Node.ac*t))

def byBirth (g : Panel) (capb : Expr) : List Expr :=
  let G := field g Node.G0
  let G1 := field g Node.G1
  let S := field g Node.bonus
  let s := field g Node.mix
  let k := field g Node.sigma
  let gs := field g Node.gs
  let zb := field g Node.aG*(1-ratio)
  let zc := field g Node.aG*ratio
  let one := essential g-num (delta/2)*capb
  let residual := one+c g*num (solo+eta)
  let dead := one-num (beta/2)*b g-num eta+num psi
  let many := one+(G-zb-num beta)*b g/(2:Rat)-num eta
  let basic := many+c g*((G-zb)/(2:Rat)+num eta)-zc*(b g+num (2*angle-angle^2)*c g)/(4:Rat)
  let reduced := basic+c g*(num (delta-rho)-s-k*b g)
  let z := 2*(num (delta+eta)-S)+(G-zb)/(2:Rat)-h g-num psi-
    (if short g then 4 else 2)*k*b g
  let inner := z-c g*(k+(h g-allot g)/(2:Rat))-zc/(4:Rat)-
    h g*(c g)^2*(num (7/64)+c g/(96:Rat))
  let outer := z-c g*(h g-B g-G1/(2:Rat))-
    h g*(c g)^2*(num (89/192)+num (53/384)*c g)
  let more := fun pi =>
    [one+gs+c g*(pi+num eta),many+c g*(pi+a g*G1/(2:Rat)+zc*num (angle^2/4))]
  (hits g).map (fun d => one+gs+c g*(field g Node.d1+num eta)+d) ++
    [residual,b g*residual+num solo*(b g-num rad),
     dead+c g*num (delta-beta+eta+gamma),dead+c g*num lamR,
     dead+c g*(a g*G1/(2:Rat)+num (lamR-win))] ++
    more (num mu*(num L-b g)) ++ more (num (mu*(L-y0))) ++
    [basic,reduced,b g*basic+(c g)^2*inner/(4:Rat),b g*reduced+(c g)^2*inner/(4:Rat),
      b g*basic+(c g)^2*outer/(4:Rat),b g*reduced+(c g)^2*outer/(4:Rat)]

def tests (g : Panel) : List Expr :=
  controls g ++ [free g] ++ byBirth g (b g) ++
    (if right g ≤ cap then [] else byBirth g (num (cap^2/right g)))

def passes (g : Panel) := (tests g).all test

end Aloha.Tests
