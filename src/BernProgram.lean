import Packed

/-! A small polynomial language. All leaves are explicit rational
constants, affine functions of the panel coordinate, or the ratio v. -/
namespace Aloha.Bern

inductive Expr where
  | num (q : Rat)
  | affine (l r : Rat)
  | ratio
  | plus (p q : Expr)
  | times (p q : Expr)
  | opp (p : Expr)
  | raise (p : Expr) (n : Nat)

namespace Expr

instance : Add Expr := ⟨plus⟩
instance : Mul Expr := ⟨times⟩
instance : Neg Expr := ⟨opp⟩
instance : Sub Expr := ⟨fun p q => plus p (opp q)⟩
instance : OfNat Expr n := ⟨num n⟩
instance : HPow Expr Nat Expr := ⟨raise⟩
instance : HDiv Expr Rat Expr := ⟨fun p q => times p (num (1/q))⟩

def compile (a b : Rat) : Expr → Pack
  | num q => const q
  | affine l r => line l r
  | ratio => band a b
  | plus p q => compile a b p + compile a b q
  | times p q => compile a b p * compile a b q
  | opp p => -compile a b p
  | raise p n => (compile a b p)^n

def splitTest (p : Expr) (a b : Rat) : Nat → Bool
  | 0 => check (compile a b p)
  | k+1 =>
      check (compile a b p) ||
      (splitTest p a ((a+b)/2) k && splitTest p ((a+b)/2) b k)

def test (p : Expr) := splitTest p 0 1 4

end Expr
end Aloha.Bern
