import ExponentialData
import Extensions

/-! Soundness of the outward rounding, Taylor remainder and seven
squarings, including reciprocal bounds at negative arguments. -/
namespace Aloha.ExpBox
open Finset
noncomputable section

def Fits (x : Box) (a : ℝ) := (x.lo:ℝ) ≤ scale*a ∧ (scale:ℝ)*a ≤ x.hi

theorem sc : 0 < (scale:ℝ) := by norm_num [scale]
theorem oneFits : Fits one 1 := by simp [one,Fits]

theorem addFits {x y : Box} {a b : ℝ} (p : Fits x a) (q : Fits y b) :
    Fits (plus x y) (a+b) := by
  simp only [Fits,plus,mul_add,Nat.cast_add]
  exact ⟨add_le_add p.1 q.1,add_le_add p.2 q.2⟩

theorem up_le {m d : ℕ} (h : 0 < d) : m ≤ up m d * d := by
  have l := Nat.lt_div_mul_add (a := m+d-1) h
  unfold up
  omega

theorem cast_down (m d : ℕ) : ((m/d : ℕ) : ℝ)*d ≤ m := by exact_mod_cast Nat.div_mul_le_self m d
theorem cast_up (m : ℕ) {d : ℕ} (hd : 0 < d) : (m:ℝ) ≤ (up m d:ℝ)*d := by
  exact_mod_cast up_le (m:=m) hd

theorem stepFits {x : Box} {a : ℝ} (p : Fits x a) (m : ℕ) {d : ℕ} (hd : 0 < d) :
    Fits (step m d x) (a*m/d) := by
  have dp : 0 < (d:ℝ) := by positivity
  simp only [Fits,step,← mul_div_assoc]
  constructor
  · apply (le_div_iff₀ dp).mpr
    apply (cast_down (x.lo*m) d).trans
    push_cast
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right p.1 (by positivity)
  · apply (div_le_iff₀ dp).mpr
    apply le_trans _ (cast_up (x.hi*m) hd)
    push_cast
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right p.2 (by positivity)

theorem squareFits {x : Box} {a : ℝ} (p : Fits x a) : Fits (square x) (a*a) := by
  have an := (Nat.cast_nonneg x.lo).trans p.1
  constructor
  · apply (mul_le_mul_iff_left₀ sc).mp
    apply (cast_down (x.lo*x.lo) scale).trans
    push_cast
    linarith only [mul_self_le_mul_self (Nat.cast_nonneg _) p.1]
  · apply (mul_le_mul_iff_left₀ sc).mp
    apply le_trans _ (cast_up (x.hi*x.hi) (by decide : 0 < scale))
    push_cast
    linarith only [mul_self_le_mul_self an p.2]

theorem taylorFits (m : ℕ) {d : ℕ} (hd : 0 < d) (k : ℕ) :
    Fits (series m d k).term (((m:ℝ)/d)^k/k.factorial) ∧
    Fits (series m d k).sum (∑ i ∈ range (k+1), ((m:ℝ)/d)^i/i.factorial) := by
  induction k with
  | zero => simp [series,oneFits]
  | succ k ih =>
    have step := stepFits ih.1 m (d:=(k+1)*d) (by positivity)
    have id : ((m:ℝ)/d)^(k+1)/(k+1).factorial =
        (((m:ℝ)/d)^k/k.factorial)*m/((↑((k+1)*d:ℕ)):ℝ) := by
      rw [pow_succ,Nat.factorial_succ]
      push_cast
      field_simp
    rw [sum_range_succ _ (k+1),id]
    exact ⟨step,addFits ih.2 step⟩

theorem reduceFits (m : ℕ) {d : ℕ} (hd : 0 < d) (le : m ≤ d) :
    Fits (reduce m d) (Real.exp ((m:ℝ)/d)) := by
  let x := (m:ℝ)/d
  have xn : 0 ≤ x := by unfold x; positivity
  have xe : x ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast le)
  obtain ⟨p,q⟩ := taylorFits m hd 26
  have hi : Real.exp x ≤ (∑ i ∈ range 27, x^i/i.factorial) + 2*(x^26/(26:ℕ).factorial) := by
    rw [sum_range_succ _ 26]
    apply (Real.exp_bound' xn xe (by decide : 0 < 26)).trans
    push_cast
    linarith only [show 0 ≤ x^26/((26:ℕ).factorial:ℝ) by positivity]
  constructor
  · exact q.1.trans (mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg xn 27) sc.le)
  · apply (mul_le_mul_of_nonneg_left hi sc.le).trans
    simp only [reduce,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    unfold x
    linarith only [q.2,p.2]

theorem powers {x : Box} {a : ℝ} (p : Fits x a) (k : ℕ) :
    Fits (squares x k) (a^(2^k)) := by
  induction k with
  | zero => simpa [squares]
  | succ k ih =>
    rw [pow_succ 2, pow_mul,sq]
    exact squareFits ih

theorem oneLower (m d k : ℕ) : scale ≤ (series m d k).sum.lo := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact ih.trans (Nat.le_add_right _ _)

theorem lowerSquaring (x : Box) (h : scale ≤ x.lo) (k : ℕ) : scale ≤ (squares x k).lo := by
  induction k with
  | zero => exact h
  | succ k ih =>
    exact (Nat.le_div_iff_mul_le (by decide : 0 < scale)).mpr (Nat.mul_le_mul ih ih)

theorem rawFits {q : ℚ} (h : rangeOK q = true) : Fits (raw q) (Real.exp |(q:ℝ)|) := by
  have dp := q.den_pos
  have d : 0 < (q.den : ℝ) := by positivity
  have eq : |(q:ℝ)| = (q.num.natAbs:ℝ)/q.den := by
    rw [Rat.cast_def,abs_div,abs_of_pos d,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  have b : |(q:ℝ)| ≤ 128 := by
    obtain ⟨l,u⟩ := of_decide_eq_true h
    exact abs_le.mpr ⟨by exact_mod_cast l,by exact_mod_cast u⟩
  rw [eq] at b ⊢
  have le : q.num.natAbs ≤ 128*q.den := by exact_mod_cast (div_le_iff₀ d).mp b
  have t := powers (reduceFits _ (by positivity) le) 7
  rw [← Real.exp_nat_mul] at t
  push_cast at t
  rw [show (128:ℝ)*(q.num.natAbs/(128*(q.den:ℝ))) = (q.num.natAbs:ℝ)/q.den by ring] at t
  exact t

theorem reduceLower (m d : ℕ) : scale ≤ (reduce m d).lo := by
  simp only [reduce]
  exact oneLower m d 26

theorem rawLower (q : ℚ) : scale ≤ (raw q).lo := by
  unfold raw
  apply lowerSquaring
  exact reduceLower _ _

theorem enclosure {q : ℚ} (h : rangeOK q = true) :
    0 < (lower q:ℝ) ∧ (lower q:ℝ) ≤ Real.exp (q:ℝ) ∧ Real.exp (q:ℝ) ≤ (upper q:ℝ) := by
  have z := rawLower q
  have s := sc
  have lp : 0 < ((raw q).lo:ℝ) := sc.trans_le (by exact_mod_cast z)
  obtain ⟨l,r⟩ := rawFits h
  have hp := lp.trans_le (l.trans r)
  by_cases neg : q < 0
  · have ne : (q:ℝ) < 0 := by exact_mod_cast neg
    rw [abs_of_neg ne,Real.exp_neg,← div_eq_mul_inv] at l r
    simp only [lower,upper,if_pos neg,Rat.cast_div,Rat.cast_natCast]
    refine ⟨by positivity,?_,?_⟩
    · exact (div_le_iff₀ hp).mpr (by linarith only [(div_le_iff₀ (Real.exp_pos _)).mp r])
    · exact (le_div_iff₀ lp).mpr (by linarith only [(le_div_iff₀ (Real.exp_pos _)).mp l])
  · have nn : 0 ≤ (q:ℝ) := by exact_mod_cast le_of_not_gt neg
    rw [abs_of_nonneg nn] at l r
    simp only [lower,upper,if_neg neg,Rat.cast_div,Rat.cast_natCast]
    exact ⟨by positivity,(div_le_iff₀ s).mpr (by linarith),(le_div_iff₀ s).mpr (by linarith)⟩

#print axioms enclosure
end
end Aloha.ExpBox
