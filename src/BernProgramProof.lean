import BernProgram
import Bernstein

namespace Aloha.Bern.Expr
open Aloha.Matrix
noncomputable section

def eval (x y : ℝ) : Expr → ℝ
  | num q => q
  | affine l r => lerp x l r
  | ratio => y
  | plus p q => eval x y p + eval x y q
  | times p q => eval x y p * eval x y q
  | opp p => -eval x y p
  | raise p n => (eval x y p)^n

@[simp] theorem eval_num (x y : ℝ) (r : ℚ) : eval x y (num r) = r := rfl
@[simp] theorem eval_affine (x y : ℝ) (l r : ℚ) : eval x y (affine l r) = lerp x l r := rfl
@[simp] theorem eval_ratio (x y : ℝ) : eval x y ratio = y := rfl
@[simp] theorem eval_nat (x y : ℝ) (n : ℕ) :
    eval x y (OfNat.ofNat n) = (n:ℝ) := Rat.cast_natCast n
@[simp] theorem eval_add (x y : ℝ) (p q : Expr) :
    eval x y (p+q) = eval x y p + eval x y q := rfl
@[simp] theorem eval_sub (x y : ℝ) (p q : Expr) :
    eval x y (p-q) = eval x y p - eval x y q := rfl
@[simp] theorem eval_mul (x y : ℝ) (p q : Expr) :
    eval x y (p*q) = eval x y p * eval x y q := rfl
@[simp] theorem eval_neg (x y : ℝ) (p : Expr) : eval x y (-p) = -eval x y p := rfl
@[simp] theorem eval_pow (x y : ℝ) (p : Expr) (n : ℕ) :
    eval x y (p^n) = (eval x y p)^n := rfl
@[simp] theorem eval_div (x y : ℝ) (p : Expr) (q : ℚ) :
    eval x y (p/q) = eval x y p / q := by
  change eval x y p * ((1/q:ℚ):ℝ) = _
  rw [Rat.cast_div,Rat.cast_one,one_div,div_eq_mul_inv]

theorem represents (x y : ℝ) (a b : ℚ) (p : Expr) :
    Represents x y (compile a b p) (eval x (lerp y a b) p) := by
  induction p with
  | num q => exact constValue _ _ _
  | affine l r => exact lineValue _ _ _ _
  | ratio => exact bandValue _ _ _ _
  | plus _ _ p q => exact p.add q
  | times _ _ p q => exact p.mul q
  | opp _ p => exact p.neg
  | raise _ n p => exact p.pow n

variable {x v : ℝ} {a b : ℚ} {p : Expr}

theorem certify (x0 : 0 ≤ x) (x1 : x ≤ 1) (va : (a:ℝ) ≤ v) (vb : v ≤ b)
    (h : check (compile a b p) = true) : eval x v p ≤ 0 := by
  obtain ⟨y,y0,y1,eq⟩ : ∃ y, 0 ≤ y ∧ y ≤ 1 ∧ v = lerp y a b := by
    rcases (va.trans vb).eq_or_lt with e|e
    · exact ⟨0,le_rfl,zero_le_one,by simp [lerp]; linarith⟩
    · have hp := sub_pos.mpr e
      refine ⟨(v-a)/(b-a),div_nonneg (sub_nonneg.mpr va) hp.le,
        (div_le_one hp).mpr (by linarith),?_⟩
      unfold lerp
      field_simp
      ring
  rw [eq]
  exact (represents x y a b p).nonpositive x0 x1 y0 y1 h

theorem certifiedSplit (x0 : 0 ≤ x) (x1 : x ≤ 1) (va : (a:ℝ) ≤ v) (vb : v ≤ b)
    {k : ℕ} (h : splitTest p a b k = true) : eval x v p ≤ 0 := by
  induction k generalizing a b with
  | zero => exact certify x0 x1 va vb h
  | succ k ih =>
    rcases Bool.or_eq_true _ _ |>.mp h with q|q
    · exact certify x0 x1 va vb q
    · rcases Bool.and_eq_true _ _ |>.mp q with ⟨l,r⟩
      rcases le_total v (((a+b)/2:ℚ):ℝ) with g|g
      · exact ih va g l
      · exact ih g vb r

theorem certified (h : test p = true) (x0 : 0 ≤ x) (x1 : x ≤ 1) (v0 : 0 ≤ v) (v1 : v ≤ 1) :
    eval x v p ≤ 0 :=
  certifiedSplit x0 x1 (a:=0) (b:=1) (by simpa) (by simpa) (k:=4) h

theorem allCertified {L : List Expr} (h : L.all test = true)
    (x0 : 0 ≤ x) (x1 : x ≤ 1) (v0 : 0 ≤ v) (v1 : v ≤ 1) (hp : p ∈ L) :
    eval x v p ≤ 0 :=
  certified (List.all_eq_true.mp h p hp) x0 x1 v0 v1

#print axioms certified
end
end Aloha.Bern.Expr
