import ClockPanels

/-! The normalizer and the available per-slot budget over all 109 intervals.
Both statements use the actual value at a discontinuity of the clock. -/
namespace Aloha.Normal
open Real Aloha.Matrix Numeric Pricing
noncomputable section

def point (x y : Row) (t : ℝ) := Pricing.segment (profile x.n) (profile y.n) t
def logLimit (x y : Row) (t : ℝ) := lerp t x.z y.z + allowance x.n.a y.n.a
def available (x y : Row) (t : ℝ) :=
  lerp t (budget x.n.a y.n.a x) (budget x.n.a y.n.a y)

variable {x y : Row} {t : ℝ}

theorem gapLimits (p : (x,y) ∈ gaps) : 0 < (x.n.a:ℝ) ∧ (x.n.a:ℝ) < y.n.a := by
  have v := basic (validNode (memPair (gapNodes p)).1)
  exact ⟨lt_of_lt_of_le (by norm_num : (0:ℝ)<1/20000) v.lower,leftRight (gapNodes p)⟩

theorem pointPos (p : (x,y) ∈ gaps) (l : 0 ≤ t) (r : t ≤ 1) : 0 < (point x y t).a :=
  (gapLimits p).1.trans_le (lerp_eq l r (gapLimits p).2.le).1

theorem clockDominates (p : (x,y) ∈ gaps) (l : 0 ≤ t) (r : t ≤ 1) :
    (duty x.n.a y.n.a:ℝ) ≤ clock (point x y t).a := by
  have lr := (gapLimits p).2
  rw [dutyCast]
  exact (clockPanel p).maximal (by linarith) (by linarith)
    (lerp_eq l r lr.le).1 (lerp_eq l r lr.le).2

theorem innerClock (p : (x,y) ∈ gaps) (l : 0 < t) (r : t < 1) :
    clock (point x y t).a = (duty x.n.a y.n.a:ℝ) := by
  have lr := (gapLimits p).2
  apply le_antisymm _ (clockDominates p l.le r.le)
  rw [dutyCast]
  have low : (x.n.a:ℝ) < (point x y t).a := by
    change (x.n.a:ℝ) < lerp t x.n.a y.n.a
    unfold lerp
    linarith [mul_pos l (sub_pos.mpr lr)]
  have up : (point x y t).a < (y.n.a:ℝ) := by
    change lerp t x.n.a y.n.a < (y.n.a:ℝ)
    unfold lerp
    linarith [mul_pos (sub_pos.mpr r) (sub_pos.mpr lr)]
  exact (clockPanel p).maximal low up (by linarith) (by linarith)

theorem logPanel (p : (x,y) ∈ gaps) (l : 0 ≤ t) (r : t ≤ 1) :
    log (Z (point x y t).a (point x y t).ell0 (point x y t).ell1 (clock (point x y t).a)) ≤
      logLimit x y t := by
  obtain ⟨lp,lr⟩ := gapLimits p
  obtain ⟨hx,hy⟩ := gapRows p
  have er := allowance_cast x.n.a y.n.a
  have en : 0 ≤ (allowance x.n.a y.n.a:ℝ) := le_trans (by positivity) er
  rcases l.eq_or_lt with z|ll
  · rw [← z]
    simpa [logLimit,point,Pricing.segment,profile,lerp] using
      (logNode hx).trans (le_add_of_nonneg_right en)
  rcases r.eq_or_lt with z|rr
  · rw [z]
    simpa [logLimit,point,Pricing.segment,profile,lerp] using
      (logNode hy).trans (le_add_of_nonneg_right en)
  rw [log_le_iff_le_exp (Z_pos (pointPos p l r) (clock_nn _)),innerClock p ll rr]
  have tn : 0 ≤ (duty x.n.a y.n.a:ℝ) := by rw [dutyCast]; exact clock_nn _
  have tx : (duty x.n.a y.n.a:ℝ) ≤ clock x.n.a := by
    simpa [point,Pricing.segment,profile,lerp] using clockDominates p le_rfl zero_le_one
  have ty : (duty x.n.a y.n.a:ℝ) ≤ clock y.n.a := by
    simpa [point,Pricing.segment,profile,lerp] using clockDominates p zero_le_one le_rfl
  exact normalizerChord lp lr.le l r tn er (allowance_clk (clockPanel p) lr)
    ((Z_mono _ _ lp tx).trans (node (logChecked hx)))
    ((Z_mono _ _ (lp.trans lr) ty).trans (node (logChecked hy)))

theorem payment_lerp {l r : ℝ} (p : Cut l r (15/10)) (q : Cut l r (43/10))
    (lr : l ≤ r) (s : 0 ≤ t) (e : t ≤ 1) :
    payment (lerp t l r) = lerp t (payment l) (payment r) := by
  obtain ⟨lo,hi⟩ := lerp_eq s e lr
  unfold payment
  rcases p with p|p
  · rcases q with q|q
    · rw [min_eq_left (q.trans lo),min_eq_left q,min_eq_left (q.trans lr)]
      unfold lerp
      ring
    · rw [min_eq_right (hi.trans q),min_eq_right (lr.trans q),min_eq_right q,
        max_eq_right (sub_nonneg.mpr (p.trans lo)),max_eq_right (sub_nonneg.mpr p),
        max_eq_right (sub_nonneg.mpr (p.trans lr))]
      unfold lerp
      ring
  · have u : r ≤ 43/10 := by linarith
    rw [min_eq_right (hi.trans u),min_eq_right (lr.trans u),min_eq_right u,
      max_eq_left (sub_nonpos.mpr (hi.trans p)),max_eq_left (sub_nonpos.mpr (lr.trans p)),
      max_eq_left (sub_nonpos.mpr p)]
    unfold lerp
    ring

theorem paymentPanel (p : (x,y) ∈ gaps) (l : 0 ≤ t) (r : t ≤ 1) :
    payment (point x y t).a = lerp t (payment x.n.a) (payment y.n.a) := by
  apply payment_lerp _ _ (gapLimits p).2.le l r
  · simpa [Cut] using noSkip (gapNodes p) (z:=15/10) (by decide +kernel)
  · simpa [Cut] using noSkip (gapNodes p) (z:=43/10) (by decide +kernel)

theorem budgetEq (p : (x,y) ∈ gaps) (l : 0 ≤ t) (r : t ≤ 1) :
    available x y t = Price.M-Price.omegaP*(logLimit x y t+payment (point x y t).a) := by
  rw [paymentPanel p l r]
  simp only [available,budget,Rat.cast_sub,cast_bound,Rat.cast_mul,cast_omegaP,Rat.cast_add,
    cast_tax,logLimit,lerp]
  ring

theorem budgetPanel (p : (x,y) ∈ gaps) (l : 0 ≤ t) (r : t ≤ 1) :
    available x y t + Price.omegaP *
      (log (Z (point x y t).a (point x y t).ell0 (point x y t).ell1 (clock (point x y t).a)) +
        payment (point x y t).a) ≤ Price.M := by
  rw [budgetEq p l r]
  linarith only [mul_le_mul_of_nonneg_left (logPanel p l r)
    (by norm_num [Price.omegaP] : 0 ≤ Price.omegaP)]

#print axioms logPanel
#print axioms budgetPanel
end
end Aloha.Normal
