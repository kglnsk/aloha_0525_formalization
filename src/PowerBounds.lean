import PanelChoice
namespace Aloha.TestProof
open Aloha.Tests Bern.Expr Price
noncomputable section

@[simp] theorem eval_zero (t v : ℝ) : eval t v 0 = 0 := (eval_nat t v 0).trans Nat.cast_zero
@[simp] theorem eval_one (t v : ℝ) : eval t v 1 = 1 := (eval_nat t v 1).trans Nat.cast_one
@[simp] theorem eval_two (t v : ℝ) : eval t v 2 = 2 := (eval_nat t v 2).trans (by norm_num)
@[simp] theorem eval_four (t v : ℝ) : eval t v 4 = 4 := (eval_nat t v 4).trans (by norm_num)

variable {g : Panel} {t : ℝ}

theorem powerTangent {a z : ℝ} (an : 0 ≤ a) (zp : 0 < z) (n : ℕ)
    (pos : 0 ≤ z+n*(a-z)) :
    0 ≤ z^n*(1+n/z*(a-z)) ∧ z^n*(1+n/z*(a-z)) ≤ a^n := by
  have l : 1 + (n:ℝ)/z*(a-z) = (z+n*(a-z))/z := by field_simp
  have p := div_nonneg pos zp.le
  refine ⟨mul_nonneg (by positivity) (l.symm ▸ p),?_⟩
  have b := one_add_mul_le_pow (show -2 ≤ a/z-1 by linarith [div_nonneg an zp.le]) n
  rw [show 1+(a/z-1) = a/z by ring,div_pow] at b
  rw [show 1+(n:ℝ)/z*(a-z) = 1+n*(a/z-1) by field_simp,mul_comm]
  exact (le_div_iff₀ (by positivity)).mp b

theorem anchorOK (p : InPanel g t) (k : ℕ) :
    0 < (anchor g k:ℝ) ∧ 0 ≤ (anchor g k:ℝ)+k*((prof g t).a-(anchor g k:ℝ)) := by
  have h := p.la
  have a := p.lp
  have r := p.lr
  have m : (center g:ℝ) = (ell g+endR g)/2 := by simp [center,Numeric.mid,ell,endR]
  unfold anchor
  split
  · have := mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (sub_nonneg.mpr h)
    exact ⟨a,add_nonneg a.le this⟩
  · rename_i z
    have e := (Rat.cast_nonneg (K:=ℝ)).mpr (le_of_not_gt z)
    push_cast at e
    have q := mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (sub_nonneg.mpr h)
    change 0 ≤ (center g:ℝ)-k*((center g:ℝ)-ell g) at e
    constructor <;> linarith

theorem tangentBounds (p : InPanel g t) (v : ℝ) (k : ℕ) :
    0 ≤ eval t v (tangent g k) ∧ eval t v (tangent g k) ≤ (prof g t).a^k := by
  obtain ⟨zp,qn⟩ := anchorOK p k
  simpa [tangent] using powerTangent p.ap.le zp k qn

theorem allocationTangent {l y x m : ℝ} (ly : y < l) (lx : l ≤ x) (lm : l ≤ m) :
    1-(l-y)/(x-y) ≤ (m-l)/(m-y)+(x-m)*((l-y)/(m-y)^2) := by
  have p := sub_pos.mpr (ly.trans_le lx)
  have q := sub_pos.mpr (ly.trans_le lm)
  field_simp
  linarith only [mul_nonneg (sub_nonneg.mpr ly.le) (sq_nonneg (x-m))]

theorem center_le (p : InPanel g t) : ell g ≤ (center g:ℝ) := by
  rw [show (center g:ℝ) = (ell g+endR g)/2 by simp [center,Numeric.mid,ell,endR]]
  linarith [p.lr]

theorem allotLower (p : InPanel g t) (v : ℝ) :
    initial (prof g t).a ≤ eval t v (allot g) := by
  let x := (prof g t).a
  let z := center g
  let d := a g - num z
  have q : mu*(1-f x) ≤ eval t v
      (if Numeric.L ≤ left g then num Numeric.mu *
        (num ((z-Numeric.L)/(z-Numeric.y0)) + d*num ((Numeric.L-Numeric.y0)/(z-Numeric.y0)^2)) else 0) := by
    split
    · rename_i h
      have l : L ≤ ell g := by rw [← Numeric.cast_L]; exact Rat.cast_le.mpr h
      have m := l.trans (center_le p)
      have a : L ≤ x := l.trans p.la
      have yl : y0 < L := by norm_num [y0,L]
      have f0 : f x = (L-y0)/(x-y0) := by
        unfold f
        split
        · rename_i u
          rw [le_antisymm u a,div_self (sub_pos.mpr yl).ne']
        · rfl
      rw [f0]
      simp only [d,eval_mul,eval_add,eval_sub,eval_num,eval_length,Rat.cast_div,Rat.cast_sub,
        Rat.cast_pow,Numeric.cast_L,Numeric.cast_y0,Numeric.cast_mu]
      exact mul_le_mul_of_nonneg_left (allocationTangent yl a m) mupos.le
    · rename_i h
      have k := p.cut (q:=Numeric.L) (by decide +kernel)
      have e : ¬(Numeric.L:ℝ) ≤ ell g := fun t => h (Rat.cast_le.mp t)
      have u : x ≤ L := by rw [← Numeric.cast_L]; exact p.ar.trans (k.resolve_left e)
      simp [f,u]
  have r : nu*(1-f2 x) ≤ eval t v
      (if Numeric.L2 ≤ left g then num Numeric.nu *
        (num (1-Numeric.L2/z)+d*num (Numeric.L2/z^2)) else 0) := by
    split
    · rename_i h
      have l : L2 ≤ ell g := by rw [← Numeric.cast_L2]; exact Rat.cast_le.mpr h
      have m : L2 ≤ (z:ℝ) := l.trans (center_le p)
      have a : L2 ≤ x := l.trans p.la
      have yl : 0 < L2 := by norm_num [L2]
      have f0 : f2 x = L2/x := by
        unfold f2
        split
        · rename_i u
          rw [le_antisymm u a,div_self yl.ne']
        · rfl
      rw [f0]
      simp only [d,eval_mul,eval_add,eval_sub,eval_num,eval_length,Rat.cast_div,Rat.cast_sub,
        Rat.cast_pow,Rat.cast_one,Numeric.cast_L2,Numeric.cast_nu]
      have t := allocationTangent yl a m
      simp only [sub_zero] at t
      have zp := yl.trans_le m
      rw [show ((z:ℝ)-L2)/z = 1-L2/z by field_simp] at t
      exact mul_le_mul_of_nonneg_left t nupos.le
    · rename_i h
      have k := p.cut (q:=Numeric.L2) (by decide +kernel)
      have e : ¬(Numeric.L2:ℝ) ≤ ell g := fun t => h (Rat.cast_le.mp t)
      have u : x ≤ L2 := by rw [← Numeric.cast_L2]; exact p.ar.trans (k.resolve_left e)
      simp [f2,u]
  simp only [initial,allot,eval_add,eval_num,Numeric.cast_beta]
  exact add_le_add (add_le_add le_rfl q) r

#print axioms tangentBounds
#print axioms allotLower
end
end Aloha.TestProof
