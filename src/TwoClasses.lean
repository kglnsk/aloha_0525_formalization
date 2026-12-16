import Rates

/-!
Pair volumes for two groups and the associated scalar bound.
Only the fourth and fifth multiplicities are used. This avoids the
log-convexity detour and does not require any analytic bound on exp.
-/
namespace Aloha.TwoClasses
open Price
noncomputable section

/-- Each of two disjoint classes has to be represented. The third class
of length t is unrestricted. Denominators are factorials of counts. -/
def V4 (p r t : ℝ) :=
  p^3*r/6 + p*r^3/6 + p^2*r^2/4 + p^2*r*t/2 + p*r^2*t/2 + p*r*t^2/2

def V5 (p r t : ℝ) :=
  p^4*r/24 + p*r^4/24 + p^3*r^2/12 + p^2*r^3/12 +
  p^3*r*t/6 + p*r^3*t/6 + p^2*r^2*t/4 + p^2*r*t^2/4 + p*r^2*t^2/4 + p*r*t^3/6

def R0 (c : ℝ) := 89*c^2/192 + 53*c^3/384
def R1 (c : ℝ) := 7*c^2/64 + c^3/96

def slack (p r c d : ℝ) :=
  (p-r)^2/48 + (p-r)^2*(2*c-p-r)/96 +
  7*c^2*(2*d-1)^2/192 + c^3*(2*d-1)^2*(11-3*d)/384

theorem volumeIdentity (p r c d : ℝ) (e : p + r = d*c) :
    V4 p r (c-p-r) + V5 p r (c-p-r) =
    p*r*((1-d)*R0 c + d*R1 c + slack p r c d) := by
  have eq : r = d*c-p := by linarith
  rw [eq]
  unfold V4 V5 R0 R1 slack
  ring

theorem volume (p r c d : ℝ) (hp : 0 ≤ p) (hr : 0 ≤ r) (hc : p+r ≤ c)
    (hd : d ≤ 1) (e : p + r = d*c) :
    p*r*((1-d)*R0 c + d*R1 c) ≤ V4 p r (c-p-r) + V5 p r (c-p-r) := by
  rw [volumeIdentity p r c d e]
  have c0 : 0 ≤ c := by linarith
  have s : 0 ≤ slack p r c d := by
    have := (show 0 ≤ 2*c-p-r by linarith)
    have := (show 0 ≤ 11-3*d by linarith)
    unfold slack
    positivity
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right s) (mul_nonneg hp hr)

def Iout (I Y1 G c : ℝ) := I + c*Y1 + G*angle^2*c^2/4
def Iin (I Y0 G b c : ℝ) := I + c*Y0 - G*(b*c+(2*angle-angle^2)*c^2)/4
def Zin (Z sigma G h B c : ℝ) := Z - c*(sigma+G/4+(h-B)/2) - h*R1 c
def Zout (Z h capB G1 c : ℝ) := Z - c*(h-capB-G1/2) - h*R0 c

/-- Sum over pairs avoiding E, their triple extensions and the explicit
four- and five-point extensions. Z already contains the subtraction 2s'b. -/
def away (p r b c Z sigma sp G h B capB G1 : ℝ) :=
  p*r*(Z+2*sp*b-(sigma+G/4)*(p+r)) -
  p*r*(p+r)/2*(h-B) - p*r*(c-p-r)*(h-capB-G1/2) -
  h*(V4 p r (c-p-r) + V5 p r (c-p-r))

/-- Undivided contribution on configurations meeting E; each class pays
the cross discount involving the length of the other class. -/
def meet (p r b c I Y0 Y1 G sp : ℝ) :=
  b*(I+(c-p-r)*Y1 + p*(Y0-G*(p+r)/4-sp*r) + r*(Y0-G*(p+r)/4-sp*p) -
    G*b*(p+r)/4)

theorem pairExtension (p r b c d Z sigma sp G h B capB G1 : ℝ)
    (hp : 0 ≤ p) (hr : 0 ≤ r) (hc : p+r ≤ c) (hd : d ≤ 1)
    (e : p+r = d*c) (hh : 0 ≤ h) :
    away p r b c Z sigma sp G h B capB G1 ≤
      p*r*((1-d)*Zout Z h capB G1 c + d*Zin Z sigma G h B c + 2*sp*b) := by
  have l := mul_le_mul_of_nonneg_left (volume p r c d hp hr hc hd e) hh
  unfold away
  apply le_trans (sub_le_sub_left l _)
  rw [show r = d*c-p by linarith]
  unfold Zout Zin
  exact le_of_eq (by ring)

theorem mixedIdentity (p r b c d I Y0 Y1 G sp : ℝ) (e : p+r = d*c) :
    b*((1-d)*Iout I Y1 G c + d*Iin I Y0 G b c) - 2*sp*b*p*r -
      meet p r b c I Y0 Y1 G sp =
    b*G*(p+r-angle*c)^2/4 := by
  rw [show r = d*c-p by linarith]
  unfold Iout Iin meet
  ring

theorem proportion {p r c d : ℝ} (_hc : 0 ≤ c) (hd : 0 ≤ d)
    (hi : d ≤ 1) (e : p+r = d*c) : p*r ≤ d*(c^2/4) := by
  calc
    p*r ≤ (p+r)^2/4 := by nlinarith [sq_nonneg (p-r)]
    _ = d^2*c^2/4 := by rw [e]; ring
    _ ≤ d*(c^2/4) := by
      have := mul_nonneg (mul_nonneg hd (sub_nonneg.mpr hi)) (sq_nonneg c)
      linarith

theorem combine (p r b c d io ii zo zi : ℝ) (hp : 0 ≤ p) (hr : 0 ≤ r)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (hi : d ≤ 1)
    (e : p+r = d*c) (out : io ≤ 0) (inn : ii ≤ 0)
    (last : b*ii+c^2/4*max zi zo ≤ 0) :
    b*((1-d)*io + d*ii) + p*r*((1-d)*zo + d*zi) ≤ 0 := by
  let Z := max zi zo
  have lo : (1-d)*zo+d*zi ≤ Z := by
    calc
      _ ≤ (1-d)*Z+d*Z := add_le_add
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (sub_nonneg.mpr hi))
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hd)
      _ = Z := by ring
  have i0 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sub_nonneg.mpr hi) hb) out
  have term := mul_le_mul_of_nonneg_left lo (mul_nonneg hp hr)
  by_cases pos : 0 ≤ Z
  · have rank := mul_le_mul_of_nonneg_right (proportion hc hd hi e) pos
    have last' := mul_nonpos_of_nonneg_of_nonpos hd last
    change d*(b*ii+c^2/4*Z) ≤ 0 at last'
    linarith
  · have nonpos := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hp hr) (le_of_not_ge pos)
    have i1 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hd hb) inn
    linarith

/-- The two-group bound with both pure and mixed terms.
The cases b=0 and c=0 are included, without division by b. -/
theorem twoGroup (p r b c I Y0 Y1 Z sigma sp G h B capB G1 : ℝ)
    (hp : 0 ≤ p) (hr : 0 ≤ r) (hb : 0 ≤ b) (hc : p+r ≤ c)
    (gg : 0 ≤ G) (hh : 0 ≤ h) (out : Iout I Y1 G c ≤ 0) (inn : Iin I Y0 G b c ≤ 0)
    (last : b*Iin I Y0 G b c+c^2/4*max (Zin Z sigma G h B c) (Zout Z h capB G1 c) ≤ 0) :
    meet p r b c I Y0 Y1 G sp + away p r b c Z sigma sp G h B capB G1 ≤ 0 := by
  have c0 : 0 ≤ c := by linarith
  let d := (p+r)/c
  have d0 : 0 ≤ d := div_nonneg (add_nonneg hp hr) c0
  have d1 : d ≤ 1 := div_le_one_of_le₀ hc c0
  have e : p+r = d*c := by
    by_cases zero : c = 0
    · rw [zero,mul_zero]
      linarith
    · exact (div_mul_cancel₀ _ zero).symm
  have ext := pairExtension p r b c d Z sigma sp G h B capB G1 hp hr hc d1 e hh
  have mix := mixedIdentity p r b c d I Y0 Y1 G sp e
  have pos : 0 ≤ b*G*(p+r-angle*c)^2/4 := by positivity
  have count := combine p r b c d _ _ _ _ hp hr hb c0 d0 d1 e out inn last
  linarith

#print axioms volumeIdentity
#print axioms volume
#print axioms twoGroup
end
end Aloha.TwoClasses
