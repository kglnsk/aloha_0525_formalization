import NumericCast

/-! Transform the checked rational rows into real price inequalities.
At a fixed node the overlap ranges over its two endpoint values. -/
namespace Aloha.Pricing
open Numeric Matrix
noncomputable section

structure Quote where
  g : ℝ
  G : ℝ
  C : ℝ
  d : ℝ
  ds : ℝ
  c : ℝ
  Gbase : ℝ

def quote (n : Node) (b e : Bool) : Quote where
  g := if b then n.g1 else n.g0
  G := if b then n.G1 else n.G0
  C := if b then n.C1 else n.C0
  d := if b then n.d1 else n.d0 + if e then (n.ad : ℝ) else 0
  ds := if b then n.d1 else n.ds + if e then (n.ads : ℝ) else 0
  c := n.c + if e then (n.ac : ℝ) else 0
  Gbase := if b then n.G1 else (n.G0 : ℝ) - if e then (n.aG : ℝ) else 0

def j (r : Bool) : ℝ := kind r
def f (r : Bool) : ℝ := factor r
def q (b r : Bool) (m : ℝ) : ℝ := if b ∧ m ≠ 0 then theta (j r) m else 0
def diag (b r : Bool) (m : ℝ) (p : Quote) : ℝ :=
  if m = 0 then p.G else
  p.C + p.G - if b then Shape.zeta*(1 - tangentP (q b r m)) else p.c

def Y (b r : Bool) (m : ℝ) (p : Quote) : ℝ :=
  (if m = 0 then p.d else p.ds) + m * f r * Price.J - Shape.zeta * Matrix.tilt (q b r m)

def P (b r : Bool) (m : ℝ) (p : Quote) : ℝ := max (Price.delta - Y b r m p) 0

structure Conditions (b r : Bool) (m : ℝ) (p : Quote) : Prop where
  y : p.d ≤ Y b r m p
  cone : Cone ((j r + m)/2) p.g (diag b r m p) (Price.delta - Y b r m p)

structure Base (p : Quote) : Prop where
  d : p.d ≤ Price.delta
  cone : Cone 1 p.g p.Gbase (Price.delta - p.d)

theorem one_j (r : Bool) : 1 ≤ j r := by cases r <;> norm_num [j,kind]

theorem phi_f (r : Bool) : Price.phi ≤ f r := by
  cases r <;> norm_num [f,factor,Price.phi,Numeric.phi]

theorem castRow {n : Node} {b e r : Bool} {m : ℚ} (h : row n b e r m = true) :
    Conditions b r m (quote n b e) := by
  simp only [row,decide_eq_true_eq] at h
  obtain ⟨hg,ha,hy,hd⟩ := h
  have g' := (Rat.cast_nonneg (K:=ℝ)).mpr hg
  have a' := (Rat.cast_nonneg (K:=ℝ)).mpr ha
  have y' := (Rat.cast_le (K:=ℝ)).mpr hy
  have d' := (Rat.cast_le (K:=ℝ)).mpr hd
  refine ⟨?_,?_,?_,?_⟩
  · simpa [quote,Y,q,j,f,theta,castIf] using y'
  · simpa [quote,castIf] using g'
  · simpa [quote,diag,q,j,theta,castIf] using a'
  · rw [div_mul_eq_mul_div,div_le_iff₀ (by norm_num : (0:ℝ) < 2),mul_comm _ (2:ℝ),← mul_assoc]
    simpa [quote,Y,diag,q,j,f,theta,castIf] using d'

theorem validDegree {n : Node} {k : ℕ} (h : valid n = true) (hk : k ∈ grid) (b e r : Bool) :
    Conditions b r (k/3 : ℝ) (quote n b e) := by
  have ht := List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp h).2 k hk
  simp only [atDegree,Bool.and_eq_true] at ht
  have hrow : row n b e r ((k:ℚ)/3) = true := by
    rcases ht with ⟨⟨⟨⟨⟨u,v⟩,w⟩,x⟩,y⟩,z⟩
    cases b <;> cases e <;> cases r <;> assumption
  simpa using castRow hrow

end
end Aloha.Pricing
