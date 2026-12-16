import LogData

/-! Common rational inputs of the polynomial tests on one interval. -/
namespace Aloha.Numeric

def onRange (l r : Rat) := decide (4/100 ≤ l ∧ r ≤ 122/100)
def allowance (l r : Rat) :=
  let u := (r-l)^2 / (4*l^2)
  if onRange l r then max u ((r-l)^2 * lam^2 / 32) else u

def mid (l r : Rat) := (l+r)/2
def duty (l r : Rat) := duration (mid l r)
def budget (l r : Rat) (x : Row) := bound-omegaP*(x.z+allowance l r+tax x.n.a)
def feeMax (r : Rat) := beta+mu+if L2 < r then nu else 0
def send : Rat := 13/20
def slope : Rat := 986/1000
def top : Rat := 505/1000
def stepAt (x : Rat) := min top (slope*x)

end Aloha.Numeric
