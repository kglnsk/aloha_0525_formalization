import GainFormula
import NormalPanels

/-! Lower bound for the gain on an entire panel. No quadrature
is used. The lower bound is valid for any truncation length. -/
namespace Aloha.Normal
open Real MeasureTheory Finset
noncomputable section

def coefficient (x T E : ℝ) (n : ℕ) :=
  (1-E*(∑ i ∈ range (n+1), (x*T)^i/i.factorial))/x^(n+1)

def gainPoly (r T E c : ℝ) (N : ℕ) :=
  (693/1000)*c*(∑ i ∈ range N, (r-c)^i*coefficient (15/10+r) T E i)

theorem coefficientExact {x : ℝ} (xp : 0 < x) (T : ℝ) (n : ℕ) :
    coefficient x T (exp (-(x*T))) n = Moment.I (-x) T n/n.factorial := by
  induction n with
  | zero =>
    have h := Moment.mul_I0 (-x) T
    rw [neg_mul,neg_mul] at h
    simp [coefficient]
    field_simp
    linarith
  | succ n ih =>
    have h := Moment.mul_I (-x) T n
    rw [neg_mul,neg_mul] at h
    unfold coefficient at ih ⊢
    rw [sum_range_succ _ (n+1),Nat.factorial_succ]
    push_cast
    have d := Nat.factorial_pos n
    have q := (div_eq_div_iff (pow_ne_zero _ xp.ne') (by positivity)).mp ih
    rw [div_eq_div_iff (pow_ne_zero _ xp.ne') (by positivity)]
    rw [show (x*T)^(n+1)=x^(n+1)*T^(n+1) by rw [mul_pow]]
    field_simp
    rw [pow_succ x (n+1)]
    linarith only [congrArg (fun z => x^(n+1)*z) h,congrArg (fun z => ((n:ℝ)+1)*z) q]

theorem coefficientLower {x T E : ℝ} (xp : 0 < x) (tn : 0 ≤ T) (e : exp (-(x*T)) ≤ E)
    (n : ℕ) : coefficient x T E n ≤ Moment.I (-x) T n/n.factorial := by
  rw [← coefficientExact xp]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right e (sum_nonneg (by intros; positivity))) _

theorem seriesLower {x T d E : ℝ} (xp : 0 < x) (tn : 0 ≤ T) (dn : 0 ≤ d)
    (e : exp (-(x*T)) ≤ E) (N : ℕ) :
    (∑ i ∈ range N, d^i*coefficient x T E i) ≤
      ∫ u in (0:ℝ)..T, exp ((d-x)*u) := by
  let f := fun (i : ℕ) (u : ℝ) => (d^i/(i.factorial:ℝ))*(u^i*exp (-x*u))
  have cont : ∀ i, Continuous (f i) := by intro; unfold f; fun_prop
  have cmp : (∑ i ∈ range N, d^i*coefficient x T E i) ≤
      ∑ i ∈ range N, ∫ u in (0:ℝ)..T, f i u := by
    refine sum_le_sum fun i _ => ?_
    unfold f
    rw [intervalIntegral.integral_const_mul,div_mul_eq_mul_div,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (coefficientLower xp tn e i) (by positivity)
  rw [← intervalIntegral.integral_finsetSum
    (f:=f) (fun i _ => (cont i).intervalIntegrable _ _)] at cmp
  apply cmp.trans
  apply intervalIntegral.integral_mono_on tn
  · apply Continuous.intervalIntegrable
    exact continuous_finsetSum _ (fun i _ => cont i)
  · apply Continuous.intervalIntegrable
    fun_prop
  intro u hu
  have h := sum_le_exp_of_nonneg (mul_nonneg dn hu.1) N
  rw [show (d-x)*u=d*u+-x*u by ring,exp_add]
  apply le_trans _ (mul_le_mul_of_nonneg_right h (exp_pos (-x*u)).le)
  rw [sum_mul]
  exact sum_le_sum (fun i _ => by unfold f; rw [mul_pow]; apply le_of_eq; ring)

theorem gainLower {r T a E c : ℝ} (cn : 0 ≤ c) (cr : c ≤ r) (tn : 0 ≤ T)
    (tc : T ≤ clock a) (e : exp (-((15/10+r)*T)) ≤ E) (N : ℕ) :
    gainPoly r T E c N ≤ gain a c := by
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have s := seriesLower (by linarith : 0 < 15/10+r) tn (sub_nonneg.mpr cr) e N
  rw [show r-c-(15/10+r)=-(15/10+c) by ring] at s
  apply s.trans
  apply intervalIntegral.integral_mono_interval le_rfl tn tc
  · exact Filter.Eventually.of_forall (fun u => (exp_pos _).le)
  · apply Continuous.intervalIntegrable
    fun_prop

theorem gainPanel {x y : Numeric.Row} {t c : ℝ} (p : (x,y) ∈ Numeric.gaps)
    (l : 0 ≤ t) (r : t ≤ 1) (cn : 0 ≤ c) (ca : c ≤ (point x y t).a) :
    let T := Numeric.duty x.n.a y.n.a
    let E := ExpBox.upper (-((15/10+y.n.a)*T))
    gainPoly y.n.a T E c 5 ≤ gain (point x y t).a c := by
  intro T E
  obtain ⟨hl,hr⟩ := gapLimits p
  have hn := (basicRight p)
  have Tn : 0 ≤ (T:ℝ) := by unfold T; rw [dutyCast]; exact clock_nn _
  have Tu : (T:ℝ) ≤ 3 := by unfold T; rw [dutyCast]; unfold clock; split_ifs <;> norm_num
  have rng : ExpBox.rangeOK (-((15/10+y.n.a)*T)) = true := by
    apply decide_eq_true
    have a1 := mul_nonneg (by linarith : 0 ≤ 15/10+(y.n.a:ℝ)) Tn
    have a2 := mul_le_mul (by linarith : 15/10+(y.n.a:ℝ) ≤ 15/10+7) Tu Tn (by norm_num)
    constructor
    · apply (Rat.cast_le (K:=ℝ)).mp
      push_cast
      linarith
    · apply (Rat.cast_le (K:=ℝ)).mp
      push_cast
      linarith
  apply gainLower cn (ca.trans (lerp_eq l r hr.le).2) Tn (clockDominates p l r)
  simpa only [Rat.cast_neg,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_add] using
    (ExpBox.enclosure rng).2.2
where
  basicRight {x y : Numeric.Row} (p : (x,y) ∈ Numeric.gaps) : (y.n.a:ℝ) ≤ 7 :=
    (Pricing.basic (Numeric.validNode (Numeric.memPair (gapNodes p)).2)).upper

#print axioms gainPanel
end
end Aloha.Normal
