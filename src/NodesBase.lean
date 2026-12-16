import Std
/-! Raw rational data of the numerical witness.
The five scaled slope fields contain the product of a slope and a node
abscissa. They are never obtained by floating point conversion. -/
namespace Aloha.Numeric

structure Node where
  a : Rat
  ell0 : Rat
  ell1 : Rat
  g0 : Rat
  g1 : Rat
  G0 : Rat
  G1 : Rat
  d0 : Rat
  d1 : Rat
  C0 : Rat
  C1 : Rat
  ds : Rat
  sigma : Rat
  ad : Rat
  aG : Rat
  ac : Rat
  c : Rat
  ads : Rat
  bonus : Rat
  mix : Rat
  Gs : Rat
  gs : Rat

def bound : Rat := 21/40
def low : Rat := 1/20000
def high : Rat := 7
def delta : Rat := 24671/100000
def eps : Rat := 9478/1000000
def zeta : Rat := delta - eps
def beta : Rat := 156812/1000000
def phi : Rat := 77/100
def J : Rat := (14/100)*delta/2
def nu : Rat := 2*phi*J
def mu : Rat := 49822/1000000
def rho : Rat := 18936/100000
def eta : Rat := 978/100000
def psi : Rat := 814/100000
def rad : Rat := 535/1000
def solo : Rat := 6973/100000
def cap : Rat := 1535/1000
def L : Rat := 1376/1000
def L2 : Rat := 1515/1000
def y0 : Rat := 8/10
def gamma : Rat := 2/1000
def lamR : Rat := mu*L
def W : Rat := lamR + nu*L2
def win : Rat := beta - (4+2*phi)*J
def cold : Rat := 8/3*J
def cfree : Rat := (8/3+2*phi)*J
def alpha : Rat := 590099/1000000
def omegaP : Rat := 279078/10000000
def lam : Rat := 13/2
def bits : Rat := 693/1000
def angle : Rat := 4/5

def tilt (q : Rat) : Rat := if q = 0 then 0 else
  let z := (1-q)/(2*q)
  (1+6*z+12*z^2)/(1+6*z+6*z^2)^2
def piT (q : Rat) : Rat := if q = 0 then 0 else
  let z := (1-q)/(2*q)
  (1+4*z)/(1+6*z+6*z^2)+2*z*tilt q
def tauMax := tilt (19/100)

def baseCheck (n : Node) : Bool :=
  [n.g0,n.g1,n.G0,n.G1,n.d0,n.d1,n.C0,n.C1,n.ds,n.sigma,
    n.ad,n.aG,n.ac,n.c,n.ads,n.bonus,n.mix,n.Gs,n.gs].all (fun u => decide (0 ≤ u)) &&
  decide (
    low ≤ n.a ∧ n.a ≤ high ∧ eps ≤ n.d0 ∧ eps ≤ n.d1 ∧ eps ≤ n.ds ∧ n.ds ≤ n.d0 ∧
    n.d0+n.ad ≤ delta ∧ n.d1 ≤ delta ∧ n.ds+n.ads ≤ delta ∧
    n.aG ≤ n.G0 ∧ n.c+n.ac ≤ n.C0+n.G0 ∧
    2*solo*rad ≤ min n.c n.C0*(cap-rad) ∧
    n.gs ≤ gamma ∧ n.Gs ≤ n.G1 ∧ n.bonus^2 ≤ n.gs*n.Gs ∧ n.bonus ≤ 4*phi*J ∧
    n.mix ≤ n.bonus ∧ n.mix ≤ delta-rho ∧ n.mix ≤ delta-rho-lamR-J*L2+win ∧
    n.sigma ≤ mu ∧ delta ≤ n.C0+n.G0 ∧ zeta ≤ n.C1 ∧ delta ≤ n.C1+n.G1 ∧
    2*delta ≤ n.C1+n.G1+cold ∧
    2*(W+(delta-beta)*L+delta*tauMax) ≤ n.C0+n.G0 ∧
    2*cap*n.sigma+n.Gs ≤ n.C1+n.G1-zeta)

def kind (rev : Bool) : Rat := if rev then 2 else 1
def factor (rev : Bool) : Rat := if rev then 1 else phi

def row (n : Node) (busy endOverlap rev : Bool) (m : Rat) : Bool :=
  let j := kind rev
  let g := if busy then n.g1 else n.g0
  let C := if busy then n.C1 else n.C0
  let G := if busy then n.G1 else n.G0
  let q := if busy && m != 0 then max (19/100-(j+m-2)/100) 0 else 0
  let d := if busy then n.d1 else n.d0 + if endOverlap then n.ad else 0
  let ds := if busy then n.d1 else n.ds + if endOverlap then n.ads else 0
  let A := if m = 0 then G else
    C+G-(if busy then zeta*(1-piT q) else n.c+if endOverlap then n.ac else 0)
  let y := (if m = 0 then d else ds)+m*factor rev*J-zeta*tilt q
  decide (0 ≤ g ∧ 0 ≤ A ∧ d ≤ y ∧ (j+m)*(max (delta-y) 0)^2 ≤ 2*g*A)

/-- For n=0 the adjusted matrix uses G minus the scaled slope, and the base matrix uses G. -/
def crossCheck (n : Node) : Bool :=
  decide ((delta-n.d0-n.ad)^2 ≤ n.g0*(n.G0-n.aG) ∧
          (delta-n.d0)^2 ≤ n.g0*n.G0 ∧ (delta-n.d1)^2 ≤ n.g1*n.G1)

def atDegree (n : Node) (k : Nat) :=
  let m := (k:Rat)/3
  row n false false false m && row n false false true m &&
  row n false true false m && row n false true true m &&
  row n true false false m && row n true false true m

def grid := 0 :: (List.range 60).map (fun i => i + 3)
def valid (n : Node) := baseCheck n && crossCheck n && grid.all (atDegree n)

end Aloha.Numeric
