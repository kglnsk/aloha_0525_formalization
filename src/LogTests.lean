import NodesBase
import ExponentialData

/-! Exact verification for the normalizer, bit constants and log λ.
The proposed upper logarithms at the mesh nodes are untrusted inputs. -/
namespace Aloha.Numeric
open ExpBox

def duration (a : Rat) : Rat :=
  if 4/10 ≤ a ∧ a ≤ 122/100 then 3
  else if 16/100 ≤ a ∧ a < 4/10 then 22/10
  else if 4/100 ≤ a ∧ a < 16/100 then 135/100
  else 0

def tax (a : Rat) := 37/160 * max 0 (min (43/10) a - 15/10)
def lnLam : Rat := 18718021769/10000000000
def base : Rat := 1+omegaP*(lam-1-lnLam)
def bitsHi : Rat := 6932/10000

def constants : Bool :=
  [bits,bitsHi,lnLam,high].all rangeOK &&
    decide (upper bits < 2 ∧ 2 < lower bitsHi ∧ upper lnLam ≤ lam ∧ 1 < lower high)

def normalTest (n : Node) (z : Rat) : Bool :=
  let x := lam*n.a
  let s := -duration n.a*n.a
  [x,n.ell0,n.ell1,s,z].all rangeOK &&
    let B := lower z - 1
    let u := upper n.ell0
    let v := upper n.ell1
    let E := lower x
    let p := 1-lower s
    decide (0 < x ∧ 0 ≤ B ∧ 0 ≤ p ∧
      u-1+x*(v-1) ≤ E*B ∧ x*(v-1) ≤ (E-1)*B ∧ p*x*v ≤ (E-1-x)*B)

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
theorem constantsVerified : constants = true := by decide +kernel

#print axioms constantsVerified
end Aloha.Numeric
