import NodesBase
/-! Profiles for the two unbounded families of lengths.
The stored abscissa is the endpoint of the corresponding range. -/
namespace Aloha.Numeric

def tiny : Node :=
  let d := 11/1000
  let G := 112/1000
  let H := 205/1000
  ⟨low,0,0,(delta-d)^2/G,1,G,H,d,d,bound-G,bound-H-cfree,d,0,0,0,0,
    14/100,0,19/1000,0,19/100,gamma⟩

def large : Node :=
  ⟨high,0,0,0,0,0,0,delta,delta,53/100,2*delta-cold,delta,0,0,0,0,2/10,0,0,0,0,0⟩

set_option maxHeartbeats 12000000
set_option maxRecDepth 8192
theorem tinyValid : valid tiny = true := by decide +kernel
theorem largeValid : valid large = true := by decide +kernel

end Aloha.Numeric
