import SeriesProof
namespace Aloha.TestProof
open Aloha.Tests Bern Bern.Expr Price Normal
noncomputable section

/-- The horizontal coordinate is t. The vertical one is the fraction
of the cell complementary to the intersection. -/
structure Location (g : Panel) (t b v : ℝ) : Prop extends Chosen g t where
  bn : 0 ≤ b
  ba : b ≤ (prof g t).a
  ratio : v = ((prof g t).a-b)/(prof g t).a

variable {g : Panel} {t v w : ℝ}

theorem Location.cn (p : Location g t w v) : 0 ≤ (prof g t).a-w := sub_nonneg.mpr p.ba
theorem Location.v0 (p : Location g t w v) : 0 ≤ v :=
  p.ratio.symm ▸ div_nonneg p.cn p.ap.le
theorem Location.v1 (p : Location g t w v) : v ≤ 1 := by
  rw [p.ratio,div_le_one p.ap]
  exact sub_le_self _ p.bn

theorem Location.c (p : Location g t w v) : eval t v (Tests.c g) = (prof g t).a-w := by
  simp only [Tests.c,eval_mul,eval_length,eval_ratio,p.ratio,mul_div_cancel₀ _ p.ap.ne']

theorem Location.b (p : Location g t w v) : eval t v (Tests.b g) = w := by
  have ap := p.ap
  simp only [Tests.b,eval_mul,eval_length,eval_sub,eval_one,eval_ratio,p.ratio]
  field_simp
  ring

theorem Location.frac (p : Location g t w v) : 1-v = w/(prof g t).a := by
  have ap := p.ap
  rw [p.ratio]
  field_simp
  ring

theorem Location.dot (p : Location g t w v) :
    (prof g t).aG*(1-v) = Scalar.dotG (prof g t).a (prof g t)*w ∧
    (prof g t).aG*v = Scalar.dotG (prof g t).a (prof g t)*((prof g t).a-w) := by
  unfold Scalar.dotG
  rw [p.frac,p.ratio]
  constructor <;> ring

theorem Location.gain (p : Location g t w v) :
    eval t v (Tests.gain g) ≤ Normal.gain (prof g t).a ((prof g t).a-w) := by
  rw [eval_gain,p.c]
  exact gainPanel (x:=g.1) (y:=g.2) p.mem p.t0 p.t1 p.cn (sub_le_self _ p.bn)

def one (g : Panel) (e : Expr) := essential g-num (Numeric.delta/2)*e

theorem onePrice (p : Location g t w v) (e : Expr)
    (birth : delta/2*eval t v e ≤ Scalar.birthShare w) :
    Scalar.I0 (prof g t).a w (full g t) (prof g t) ≤ eval t v (one g e) := by
  have sum := essentialLower p.toChosen p.v0 p.v1
  have s : eval t v (mixedSum g) ≤ ∑' k,
      Scalar.essentialTerm (prof g t).a (full g t) (((prof g t).a-w)/(prof g t).a) k := by
    conv_rhs => rw [← p.ratio]
    exact sum
  simp only [Scalar.I0,one,essential,eval_sub,eval_mul,eval_num,Rat.cast_div,Numeric.cast_delta,
    Rat.cast_ofNat,Numeric.cast_beta,Numeric.cast_omegaP,p.b]
  linarith only [s,birth,g1Bound p.toInPanel v,
    mul_le_mul_of_nonneg_left p.gain (by norm_num [omegaP] : 0 ≤ omegaP)]

theorem birthSmall {b : ℝ} (le : b ≤ cap) : Scalar.birthShare b = delta/2*b := by
  simp only [Scalar.birthShare,Scalar.birth,min_eq_left le]
  by_cases z : b = 0
  · simp [z]
  · field_simp

theorem birthLarge {b r : ℝ} (le : cap < b) (br : b ≤ r) :
    delta/2*(cap^2/r) ≤ Scalar.birthShare b := by
  rw [Scalar.birthShare,Scalar.birth,min_eq_right le.le]
  have dp := Shape.dp
  have bp := Shape.cp.trans le
  have rp := bp.trans_le br
  field_simp
  exact mul_le_mul_of_nonneg_left br (sq_nonneg _)

structure Selected (g : Panel) (t w v : ℝ) (e : Expr) : Prop extends Location g t w v where
  score : Scalar.I0 (prof g t).a w (full g t) (prof g t) ≤ eval t v (one g e)
  signs : All t v (byBirth g e)

theorem chooseBirth (p : Location g t w v) : ∃ e, Selected g t w v e := by
  obtain ⟨_,_,u,z⟩ := parts p.mem p.t0 p.t1 p.v0 p.v1
  rcases le_or_gt w cap with le|le
  · exact ⟨b g,p,onePrice p _ (by rw [p.b,birthSmall le]),u⟩
  · have h := p.ba.trans p.ar
    have r : Numeric.cap < right g := by
      apply (Rat.cast_lt (K:=ℝ)).mp
      rw [Numeric.cast_cap]
      exact le.trans_le h
    refine ⟨_,p,onePrice p _ ?_,z r⟩
    rw [eval_num,Rat.cast_div,Rat.cast_pow,Numeric.cast_cap]
    exact birthLarge le h

#print axioms chooseBirth
end
end Aloha.TestProof
