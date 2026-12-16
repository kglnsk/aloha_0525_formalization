import ExponentialProof
import NumericCast
import LogTests
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The three branches of the normalizer and the conversion from a rational
test (with cleared denominators) to an upper bound on the real log. -/
namespace Aloha.Normal
open Real Price
noncomputable section

def clock (a : ℝ) : ℝ :=
  if 4/10 ≤ a ∧ a ≤ 122/100 then 3
  else if 16/100 ≤ a ∧ a < 4/10 then 22/10
  else if 4/100 ≤ a ∧ a < 16/100 then 135/100
  else 0
def payment (a : ℝ) := 37/160 * max 0 (min (43/10) a - 15/10)
def chance (a T : ℝ) := 1-exp (-T*a)

def first (x u v : ℝ) := 1+(exp u-1+x*(exp v-1))/exp x
def second (x v : ℝ) := 1+x*(exp v-1)/(exp x-1)
def third (x v p : ℝ) := 1+p*x*exp v/(exp x-1-x)
def Z (a u v T : ℝ) :=
  max (first (lam*a) u v) (max (second (lam*a) v) (third (lam*a) v (chance a T)))

theorem lam_pos : 0 < lam := by norm_num [lam]
theorem clock_nn (a : ℝ) : 0 ≤ clock a := by unfold clock; split_ifs <;> norm_num

theorem chance_nn {a T : ℝ} (an : 0 ≤ a) (tn : 0 ≤ T) : 0 ≤ chance a T :=
  sub_nonneg.mpr (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr tn) an))

theorem denom {x : ℝ} (xp : 0 < x) : 0 < exp x-1 ∧ 0 < exp x-1-x := by
  have := add_one_lt_exp xp.ne'
  constructor <;> linarith

theorem one_le_Z {a u v T : ℝ} (ap : 0 < a) (tn : 0 ≤ T) : 1 ≤ Z a u v T := by
  apply le_trans _ (le_trans (le_max_right _ _) (le_max_right _ _))
  have p := chance_nn ap.le tn
  have x := mul_pos lam_pos ap
  have d := (denom x).2
  exact le_add_of_nonneg_right (by positivity)

theorem Z_pos {a u v T : ℝ} (ap : 0 < a) (tn : 0 ≤ T) : 0 < Z a u v T :=
  zero_lt_one.trans_le (one_le_Z ap tn)

theorem boundRatios {x u v p y E U V D B : ℝ} (xp : 0 < x) (bn : 0 ≤ B)
    (dn : 0 ≤ D) (ed : E ≤ exp x) (ul : exp u ≤ U) (vl : exp v ≤ V) (pd : p ≤ D)
    (bl : B ≤ exp y-1) (l : U-1+x*(V-1) ≤ E*B)
    (m : x*(V-1) ≤ (E-1)*B) (r : D*x*V ≤ (E-1-x)*B) :
    max (first x u v) (max (second x v) (third x v p)) ≤ exp y := by
  obtain ⟨de,du⟩ := denom xp
  have g : E*B ≤ exp x*B := mul_le_mul_of_nonneg_right ed bn
  have w := mul_le_mul_of_nonneg_left vl xp.le
  have h : ∀ a b : ℝ, 0 < b → a ≤ b*B → 1+a/b ≤ exp y := by
    intro a b hb ha
    have q := (div_le_iff₀ hb).mpr (show a ≤ B*b by linarith)
    linarith
  refine max_le (h _ _ (exp_pos _) ?_) (max_le (h _ _ de ?_) (h _ _ du ?_))
  · linarith
  · linarith
  · have f := mul_le_mul_of_nonneg_right pd (mul_nonneg xp.le (exp_pos v).le)
    have z := mul_le_mul_of_nonneg_left w dn
    linarith

theorem cast_clock (a : ℚ) : (Numeric.duration a : ℝ) = clock a := by
  simp only [Numeric.duration,clock,Numeric.castIf]
  have ll : ∀ b : ℚ, b ≤ a ↔ (b:ℝ) ≤ a := fun _ => Rat.cast_le.symm
  have uu : ∀ b : ℚ, a ≤ b ↔ (a:ℝ) ≤ b := fun _ => Rat.cast_le.symm
  have lt : ∀ b : ℚ, a < b ↔ (a:ℝ) < b := fun _ => Rat.cast_lt.symm
  simp only [ll,uu,lt,Rat.cast_div,Rat.cast_ofNat,Rat.cast_zero]

theorem cast_tax (a : ℚ) : (Numeric.tax a : ℝ) = payment a := by
  simp [Numeric.tax,payment]

theorem node {n : Numeric.Node} {z : ℚ} (h : Numeric.normalTest n z = true) :
    Z n.a n.ell0 n.ell1 (clock n.a) ≤ exp z := by
  simp only [Numeric.normalTest,Bool.and_eq_true,List.all_cons,List.all_nil,decide_eq_true_eq] at h
  rcases h with ⟨⟨hx,hu,hv,hs,hz,_⟩,hp,hb,hd,hl,hm,hr⟩
  have xp := (Rat.cast_lt (K:=ℝ)).mpr hp
  have bn := (Rat.cast_nonneg (K:=ℝ)).mpr hb
  have dn := (Rat.cast_nonneg (K:=ℝ)).mpr hd
  have l := (Rat.cast_le (K:=ℝ)).mpr hl
  have m := (Rat.cast_le (K:=ℝ)).mpr hm
  have r := (Rat.cast_le (K:=ℝ)).mpr hr
  have e := (ExpBox.enclosure hx).2.1
  have p := (ExpBox.enclosure hs).2.1
  simp only [Rat.cast_zero,Rat.cast_one,Rat.cast_mul,Rat.cast_sub,Rat.cast_add,Rat.cast_neg,
    Numeric.cast_lam,cast_clock] at xp bn dn l m r e p
  apply boundRatios xp bn dn e (ExpBox.enclosure hu).2.2 (ExpBox.enclosure hv).2.2
    _ _ l m r
  · exact sub_le_sub_left p _
  · exact sub_le_sub_right (ExpBox.enclosure hz).2.1 _

end
end Aloha.Normal
