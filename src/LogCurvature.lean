import QuadraticChord
import ExpMoments
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! The second derivative of the logarithm of the exponential moment
is the variance of a probability distribution on [0,1]. -/
namespace Aloha.Normal
open Real Aloha.Matrix
noncomputable section

def G (x : ℝ) := exp x-1-x
def R (x : ℝ) := log (G x)-2*log x
def R' (x : ℝ) := (exp x-1)/G x-2*(1/x)
def R'' (x : ℝ) := (exp x*G x-(exp x-1)^2)/(G x)^2+2/x^2

theorem Gpos {x : ℝ} (xp : 0 < x) : 0 < G x := (denom xp).2
theorem dG (x : ℝ) : HasDerivAt G (exp x-1) x :=
  ((hasDerivAt_exp x).sub_const 1).sub (hasDerivAt_id' x)

theorem dR (x : ℝ) (xp : 0 < x) : HasDerivAt R (R' x) x := by
  have v := ((dG x).log (Gpos xp).ne').sub ((hasDerivAt_log xp.ne').const_mul 2)
  simpa only [R',one_div] using! v

theorem dR' (x : ℝ) (xp : 0 < x) : HasDerivAt R' (R'' x) x := by
  have u := ((hasDerivAt_exp x).sub_const 1).div (dG x) (Gpos xp).ne'
  have w : HasDerivAt (fun y => 1/y) (-1/x^2) x := by
    simpa [one_div] using! (hasDerivAt_id' x).inv xp.ne'
  have v := u.sub (w.const_mul 2)
  rw [show (exp x*G x-(exp x-1)*(exp x-1))/(G x)^2 - 2*(-1/x^2) = R'' x by
    unfold R''; ring] at v
  exact v

theorem curvature {x : ℝ} (xp : 0 < x) : 0 ≤ R'' x ∧ R'' x ≤ 1/4 := by
  have gp := Gpos xp
  obtain ⟨p,q,d⟩ := Moment.moments x
  have a : Moment.W x 0 = G x/x^2 := by unfold G; rw [← p]; field_simp
  have b : Moment.W x 1 = (x*(exp x-1)-2*G x)/x^3 := by
    unfold G; rw [← q]
    field_simp
  have c : Moment.W x 2 = (x^2*exp x-4*x*(exp x-1)+6*G x)/x^4 := by
    unfold G; rw [← d]
    field_simp
  have v := Moment.variance xp
  rw [a,b,c,show ((x^2*exp x-4*x*(exp x-1)+6*G x)/x^4*(G x/x^2) -
      ((x*(exp x-1)-2*G x)/x^3)^2)/(G x/x^2)^2 = R'' x by
        unfold R''; field_simp; ring] at v
  exact v

def H (x : ℝ) := log (exp x-1)-x
def H' (x : ℝ) := exp x/(exp x-1)-1
def H'' (x : ℝ) := -exp x/(exp x-1)^2

theorem dH (x : ℝ) (xp : 0 < x) : HasDerivAt H (H' x) x :=
  (((hasDerivAt_exp x).sub_const 1).log (denom xp).1.ne').sub (hasDerivAt_id' x)

theorem dH' (x : ℝ) (xp : 0 < x) : HasDerivAt H' (H'' x) x := by
  have p := ((hasDerivAt_exp x).div ((hasDerivAt_exp x).sub_const 1) (denom xp).1.ne').sub_const 1
  rw [show (exp x*(exp x-1)-exp x*exp x)/(exp x-1)^2 = H'' x by unfold H''; ring] at p
  exact p

theorem lowerH {x : ℝ} (xp : 0 < x) : 0 ≤ H'' x+1/x^2 := by
  have h := (self_le_sinh_iff (x:=x/2)).mpr (by positivity)
  rw [sinh_eq] at h
  have sq := pow_le_pow_left₀ (by positivity : 0 ≤ x/2) h 2
  have E : exp x = exp (x/2)^2 := by
    rw [_root_.sq,← exp_add]
    congr 1
    ring
  have a := (denom xp).1
  unfold H''
  field_simp
  rw [E]
  rw [exp_neg] at sq
  have pos := exp_pos (x/2)
  field_simp at sq
  linarith

variable {l r t : ℝ}

theorem R_chord (lp : 0 < l) (lr : l ≤ r) (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    R (lerp t l r) ≤ lerp t (R l) (R r) := by
  simpa using chord lp lr t0 t1 le_rfl R R' R'' dR dR'
    (fun x hx => by simpa using (curvature (lp.trans_le hx)).1)

theorem invR_chord (lp : 0 < l) (lr : l ≤ r) (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    lerp t (R l) (R r) ≤ R (lerp t l r)+(r-l)^2/32 := by
  have h := chord lp lr t0 t1 (by norm_num : (0:ℝ) ≤ 1/4)
    (fun x => -R x) (fun x => -R' x) (fun x => -R'' x)
    (fun x hx => (dR x hx).neg) (fun x hx => (dR' x hx).neg)
    (fun x hx => by linarith [(curvature (lp.trans_le hx)).2])
  unfold lerp at *
  linarith

theorem invH_chord (lp : 0 < l) (lr : l ≤ r) (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    lerp t (H l) (H r) ≤ H (lerp t l r) := by
  have h := chord lp lr t0 t1 le_rfl
    (fun x => -H x) (fun x => -H' x) (fun x => -H'' x)
    (fun x hx => (dH x hx).neg) (fun x hx => (dH' x hx).neg)
    (fun x hx => by simp [H'',neg_div]; positivity)
  unfold lerp at *
  linarith

theorem Hlog_chord (lp : 0 < l) (lr : l ≤ r) (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    H (lerp t l r)-log (lerp t l r) ≤ lerp t (H l-log l) (H r-log r) := by
  have h := chord lp lr t0 t1 le_rfl
    (fun x => H x-log x) (fun x => H' x-x⁻¹) (fun x => H'' x - (-1/x^2))
    (fun x hx => (dH x hx).sub (hasDerivAt_log hx.ne'))
    (fun x hx => (dH' x hx).sub ((hasDerivAt_id' x).inv hx.ne'))
    (fun x hx => by simpa only [neg_div,sub_neg_eq_add,add_zero] using lowerH (lp.trans_le hx))
  simpa using h

#print axioms curvature
#print axioms Hlog_chord
end
end Aloha.Normal
