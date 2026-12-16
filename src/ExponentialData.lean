import Std

/-! Integer exponential enclosures used by the numerical certificate.
For negative arguments the two reciprocal bounds change order. -/
namespace Aloha.ExpBox

def scale : Nat := 10^36
def up (m d : Nat) := (m + d - 1) / d

structure Box where
  lo : Nat
  hi : Nat
  deriving Repr

def one : Box := ⟨scale,scale⟩
def plus (x y : Box) : Box := ⟨x.lo+y.lo,x.hi+y.hi⟩

def step (m d : Nat) (x : Box) : Box := ⟨x.lo*m/d,up (x.hi*m) d⟩
def square (x : Box) : Box := ⟨x.lo*x.lo/scale,up (x.hi*x.hi) scale⟩

structure Taylor where
  term : Box
  sum : Box

def series (m d : Nat) : Nat → Taylor
  | 0 => ⟨one,one⟩
  | k+1 =>
      let old := series m d k
      let b := step m ((k+1)*d) old.term
      ⟨b,plus old.sum b⟩

def reduce (m d : Nat) : Box :=
  let t := series m d 26
  ⟨t.sum.lo,t.sum.hi+2*t.term.hi⟩

def squares (x : Box) : Nat → Box
  | 0 => x
  | k+1 => square (squares x k)

def raw (q : Rat) := squares (reduce q.num.natAbs (128*q.den)) 7

def lower (q : Rat) : Rat :=
  if q < 0 then (scale:Rat)/(raw q).hi else ((raw q).lo:Rat)/scale
def upper (q : Rat) : Rat :=
  if q < 0 then (scale:Rat)/(raw q).lo else ((raw q).hi:Rat)/scale

def rangeOK (q : Rat) := decide (-128 ≤ q ∧ q ≤ 128)

end Aloha.ExpBox
