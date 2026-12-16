import WitnessGraph
import Special

/-! Convexity of the price matrix tests, the tangent range, and the
infinite tail of the degree grid. -/
namespace Aloha.Matrix
open Shape Price Graph
noncomputable section

def lerp (t a b : ℝ) := (1-t)*a+t*b

structure Cone (k g A x : ℝ) : Prop where
  gamma : 0 ≤ g
  diagonal : 0 ≤ A
  determinant : k * (max x 0)^2 ≤ g*A

variable {k g h A B x y t : ℝ}

theorem mix_term (a : Cone k g A x) (b : Cone k h B y) (kn : 0 ≤ k) :
    2*k*max x 0*max y 0 ≤ g*B+h*A := by
  let X := k*max x 0*max y 0
  have n := a.gamma
  have m := b.gamma
  have p := a.diagonal
  have q := b.diagonal
  have sq : X^2 ≤ g*A*(h*B) := by
    rw [show X^2 = (k*(max x 0)^2)*(k*(max y 0)^2) by unfold X; ring]
    exact mul_le_mul a.determinant b.determinant (by positivity) (by positivity)
  have nn : 0 ≤ g*B+h*A := by positivity
  change 2*k*max x 0*max y 0 ≤ _
  rw [show 2*k*max x 0*max y 0 = 2*X by unfold X; ring]
  by_contra v
  have r : 2*X-(g*B+h*A) > 0 := by linarith
  have s : 2*X+(g*B+h*A) > 0 := by linarith
  linarith [mul_pos r s,sq_nonneg (g*B-h*A)]

theorem lerp_nonneg (t0 : 0 ≤ t) (t1 : t ≤ 1) (a : 0 ≤ x) (b : 0 ≤ y) :
    0 ≤ lerp t x y :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr t1) a) (mul_nonneg t0 b)

theorem lerp_mono {a b : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (l : x ≤ a) (r : y ≤ b) :
    lerp t x y ≤ lerp t a b := add_le_add
  (mul_le_mul_of_nonneg_left l (sub_nonneg.mpr t1)) (mul_le_mul_of_nonneg_left r t0)

theorem Cone.chord (a : Cone k g A x) (b : Cone k h B y)
    (kn : 0 ≤ k) (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    Cone k (lerp t g h) (lerp t A B) (lerp t x y) := by
  refine ⟨lerp_nonneg t0 t1 a.gamma b.gamma,lerp_nonneg t0 t1 a.diagonal b.diagonal,?_⟩
  have cap : max (lerp t x y) 0 ≤ lerp t (max x 0) (max y 0) :=
    max_le (lerp_mono t0 t1 (le_max_left _ _) (le_max_left _ _))
      (lerp_nonneg t0 t1 (le_max_right _ _) (le_max_right _ _))
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_right _ _) cap 2) kn).trans
  unfold lerp
  linarith [mul_le_mul_of_nonneg_left a.determinant (sq_nonneg (1-t)),
    mul_le_mul_of_nonneg_left b.determinant (sq_nonneg t),
    mul_le_mul_of_nonneg_left (mix_term a b kn) (mul_nonneg (sub_nonneg.mpr t1) t0)]

theorem Cone.weaken {z : ℝ} (c : Cone k g A x) (kn : 0 ≤ k) (l : z ≤ x) :
    Cone k g A z :=
  ⟨c.gamma,c.diagonal,(mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (le_max_right _ _) (max_le_max l le_rfl) 2) kn).trans c.determinant⟩

/-- Interpolate first along a price panel and then along the overlap.
This works for different abscissae and overlap lengths on each panel. -/
theorem rectangle {g₀ g₁ A00 A01 A10 A11 x00 x01 x10 x11 u v : ℝ}
    (c00 : Cone k g₀ A00 x00) (c01 : Cone k g₀ A01 x01)
    (c10 : Cone k g₁ A10 x10) (c11 : Cone k g₁ A11 x11) (kn : 0 ≤ k)
    (u0 : 0 ≤ u) (u1 : u ≤ 1) (v0 : 0 ≤ v) (v1 : v ≤ 1) :
    Cone k (lerp u g₀ g₁)
      (lerp v (lerp u A00 A10) (lerp u A01 A11))
      (lerp v (lerp u x00 x10) (lerp u x01 x11)) := by
  have both := (c00.chord c10 kn u0 u1).chord (c01.chord c11 kn u0 u1) kn v0 v1
  rwa [show lerp v (lerp u g₀ g₁) (lerp u g₀ g₁) = lerp u g₀ g₁ by unfold lerp; ring] at both

def theta (j m : ℝ) := max (19/100 - (j+m-2)/100) 0
def center (a : ℝ) := (1-a)/(2*a)
def tilt (a : ℝ) := if a = 0 then 0 else tau (center a)
def tangentP (a : ℝ) := if a = 0 then 0 else piT (center a)
def tauMax := tau (81/38)

theorem tiltRange {a : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 19/100) :
    0 ≤ tilt a ∧ tilt a ≤ tauMax := by
  by_cases z : a = 0
  · rw [tilt,if_pos z]
    exact ⟨le_rfl,tau_nonneg (by norm_num)⟩
  have p := lt_of_le_of_ne a0 (Ne.symm z)
  have le : 81/38 ≤ center a := by
    unfold center
    apply (le_div_iff₀ (by positivity)).mpr
    linarith
  rw [tilt,if_neg z]
  exact ⟨tau_nonneg (by linarith),tauAnti (by norm_num) le⟩

theorem tiltLimit : tauMax ≤ phi*xi/2 := by norm_num [tauMax,tau,phi,xi]

theorem tangentAt {u R a : ℝ} (u0 : 0 ≤ u) (r0 : 0 ≤ R) (a0 : 0 ≤ a)
    (a1 : a ≤ 19/100) :
    tangentP a*u^2 - 2*tilt a*u*R ≤ Q u R := by
  unfold tangentP tilt
  split
  · simpa using qNonneg u0 r0
  · have z0 : 0 ≤ center a := div_nonneg (by linarith) (by positivity)
    exact tangent u0 r0 z0

theorem angleRange {j m : ℝ} (j1 : 1 ≤ j) (m1 : 1 ≤ m) :
    0 ≤ theta j m ∧ theta j m ≤ 19/100 := by
  unfold theta
  exact ⟨le_max_right _ _,max_le (by linarith) (by norm_num)⟩

theorem tail {j m f d d0 g A : ℝ} (j1 : 1 ≤ j) (m21 : 21 ≤ m)
    (ff : phi ≤ f) (dn : 0 ≤ d) (d0c : d0 ≤ delta) (gn : 0 ≤ g) (an : 0 ≤ A) :
    theta j m = 0 ∧ d0 ≤ d + m*f*J ∧ Cone ((j+m)/2) g A (delta-d-m*f*J) := by
  have mf : delta ≤ m*f*J := by
    have := mul_le_mul m21 ff (by norm_num [phi]) (by linarith)
    have p := mul_le_mul_of_nonneg_right this Jpos.le
    exact (by norm_num [delta,phi,J,xi] : delta ≤ 21*phi*J).trans p
  refine ⟨max_eq_right (by linarith),by linarith,gn,an,?_⟩
  rw [max_eq_right (by linarith : delta-d-m*f*J ≤ 0)]
  simpa using mul_nonneg gn an

theorem gridTruncation {p : ℝ → Prop} (zero : p 0)
    (rows : ∀ n : ℕ, 3 ≤ n → n < 63 → p (n/3 : ℝ))
    (large : ∀ m : ℝ, 21 ≤ m → p m) (m : ℝ) (grid : Grid m) : p m := by
  rcases grid with rfl|⟨k,lo,rfl⟩
  · exact zero
  by_cases le : k < 63
  · exact rows k lo le
  · have hi : (63:ℝ) ≤ k := by exact_mod_cast (show 63 ≤ k by omega)
    exact large _ (by linarith)

#print axioms rectangle
#print axioms tangentAt
#print axioms tail
#print axioms gridTruncation
end
end Aloha.Matrix
