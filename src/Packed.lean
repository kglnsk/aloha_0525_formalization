import Std

/-! Exact bivariate polynomials in the unnormalized Bernstein basis.
The exponent of the first variable is stored in the low dimension.
No sign is accepted before checking both the degree and the mass bound.
All large-integer arithmetic in this file reduces in the Lean kernel. -/
namespace Aloha.Bern

def stride : Nat := 8
def half : Nat := 2^1023
def radix : Nat := 2*half

structure Pack where
  dx : Nat
  dy : Nat
  z : Int
  mass : Nat
  den : Nat
  deriving Repr

def const (r : Rat) : Pack := ⟨0,0,r.num,r.num.natAbs,r.den⟩
def X : Pack := ⟨1,0,radix,1,1⟩
def Y : Pack := ⟨0,1,radix^stride,1,1⟩
def unityX : Pack := ⟨1,0,1+radix,2,1⟩
def unityY : Pack := ⟨0,1,1+radix^stride,2,1⟩

def mul (a b : Pack) : Pack :=
  ⟨a.dx+b.dx,a.dy+b.dy,a.z*b.z,a.mass*b.mass,a.den*b.den⟩

def neg (a : Pack) : Pack := {a with z := -a.z}
def expand (a : Pack) (x y : Nat) : Pack :=
  ⟨a.dx+x,a.dy+y,a.z*(1+radix:Int)^x*(1+radix^stride:Int)^y,a.mass*2^x*2^y,a.den⟩

/-- Addition at equal bidegree. -/
def join (a b : Pack) : Pack :=
  let g := a.den.gcd b.den
  let r := b.den/g
  let s := a.den/g
  ⟨a.dx,a.dy,a.z*r+b.z*s,a.mass*r+b.mass*s,a.den*r⟩

def add (a b : Pack) : Pack := join (expand a (b.dx-a.dx) (b.dy-a.dy))
  (expand b (a.dx-b.dx) (a.dy-b.dy))

instance : Add Pack := ⟨add⟩
instance : Mul Pack := ⟨mul⟩
instance : Neg Pack := ⟨neg⟩
instance : Sub Pack := ⟨fun a b => add a (neg b)⟩
instance : OfNat Pack n := ⟨const n⟩
instance : HDiv Pack Rat Pack := ⟨fun a b => mul a (const (1/b))⟩

def power (a : Pack) (k : Nat) : Pack :=
  ⟨a.dx*k,a.dy*k,a.z^k,a.mass^k,a.den^k⟩
instance : HPow Pack Nat Pack := ⟨power⟩

def line (a b : Rat) := const a+const (b-a)*X
def band (a b : Rat) := const a+const (b-a)*Y

def smallDigits (z : Nat) : Nat → Bool
  | 0 => true
  | k+1 => decide (z%radix < half) && smallDigits (z/radix) k

def mask : Nat → Nat
  | 0 => 0
  | k+1 => half+radix*mask k

def nonneg (a : Pack) := decide (a.dx < stride ∧ a.mass < half ∧ 0 ≤ a.z) &&
  decide (a.z.toNat &&& mask (a.dx+stride*a.dy+1) = 0)

def check (a : Pack) := nonneg (-a)

end Aloha.Bern
