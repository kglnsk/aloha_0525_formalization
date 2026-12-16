import NormalizerTerms

/-! Continuum bound for the normalizer from the two endpoint bounds.
The duration in this lemma is constant, including the two endpoints. -/
namespace Aloha.Normal
open Real Aloha.Matrix Price
noncomputable section

def Chord (t e w z a b c : ℝ) :=
  a/exp (lerp t w z+e) ≤ lerp t (b/exp w) (c/exp z)

variable {l r t k e w z a b c a' b' c' : ℝ}

theorem Chord.add (p : Chord t e w z a b c) (q : Chord t e w z a' b' c') :
    Chord t e w z (a+a') (b+b') (c+c') := by
  simp only [Chord,add_div,lerp] at *
  linarith

theorem Chord.max (t0 : 0 ≤ t) (t1 : t ≤ 1) (p : Chord t e w z a b c)
    (q : Chord t e w z a' b' c') : Chord t e w z (max a a') (max b b') (max c c') := by
  unfold Chord at *
  rcases le_total a a' with h|h
  · rw [max_eq_right h]
    exact q.trans (lerp_mono t0 t1
      (div_le_div_of_nonneg_right (le_max_right _ _) (exp_pos w).le)
      (div_le_div_of_nonneg_right (le_max_right _ _) (exp_pos z).le))
  · rw [max_eq_left h]
    exact p.trans (lerp_mono t0 t1
      (div_le_div_of_nonneg_right (le_max_left _ _) (exp_pos w).le)
      (div_le_div_of_nonneg_right (le_max_left _ _) (exp_pos z).le))

theorem Chord.bound (t0 : 0 ≤ t) (t1 : t ≤ 1) (p : Chord t e w z a b c)
    (bl : b ≤ exp w) (cl : c ≤ exp z) : a ≤ exp (lerp t w z + e) := by
  apply (div_le_one (exp_pos _)).mp
  apply le_trans (show a/exp _ ≤ _ from p)
  have := lerp_mono t0 t1 ((div_le_one (exp_pos _)).mpr bl) ((div_le_one (exp_pos _)).mpr cl)
  simpa [lerp] using this

theorem chord_1 (t0 : 0 ≤ t) (t1 : t ≤ 1) (en : 0 ≤ e) : Chord t e w z 1 1 1 := by
  simpa only [Chord,exp_zero] using exp_piece (u:=w) (v:=z) t0 t1
    (by simpa [lerp] using en : (0:ℝ) ≤ lerp t 0 0+e)

theorem chord_first (lp : 0 < l) (lr : l ≤ r) (t0 : 0 ≤ t) (t1 : t ≤ 1)
    (er : (r-l)^2/(4*l^2) ≤ e) (u v u' v' : ℝ) :
    Chord t e w z (first (lerp t l r) (lerp t u u') (lerp t v v'))
      (first l u v) (first r u' v') := by
  have en : 0 ≤ e := le_trans (by positivity) er
  rw [first_exp (lp.trans_le (lerp_eq t0 t1 lr).1),first_exp lp,first_exp (lp.trans_le lr)]
  apply Chord.add
  · apply Chord.add
    · apply exp_piece t0 t1
      unfold idle lerp
      linarith
    · exact exp_piece t0 t1 (success_chord lp lr t0 t1 er v v')
  · exact exp_piece t0 t1 (collision_chord lp lr t0 t1 er)

theorem chord_second (lp : 0 < l) (lr : l ≤ r) (t0 : 0 ≤ t) (t1 : t ≤ 1)
    (er : (r-l)^2/(4*l^2) ≤ e) (v v' : ℝ) :
    Chord t e w z (second (lerp t l r) (lerp t v v')) (second l v) (second r v') := by
  rw [second_exp (lp.trans_le (lerp_eq t0 t1 lr).1),second_exp lp,second_exp (lp.trans_le lr)]
  have h := invH_chord lp lr t0 t1
  apply Chord.add
  · apply exp_piece t0 t1
    have q := success_chord lp lr t0 t1 er v v'
    unfold lerp at *
    linarith
  · apply exp_piece t0 t1
    have q := collision_chord lp lr t0 t1 er
    unfold lerp at *
    linarith

theorem chord_third (lp : 0 < l) (lr : l ≤ r) (t0 : 0 ≤ t) (t1 : t ≤ 1)
    (kn : 0 ≤ k) (en : 0 ≤ e) (er : 0 < k → (r-l)^2/32 ≤ e) (v v' : ℝ) :
    Chord t e w z (third (lerp t l r) (lerp t v v') (1-exp (-(k*lerp t l r))))
      (third l v (1-exp (-(k*l)))) (third r v' (1-exp (-(k*r)))) := by
  rcases kn.eq_or_lt with q|q
  · rw [← q,zero_third,zero_third,zero_third]
    exact chord_1 t0 t1 en
  rw [third_exp (lp.trans_le (lerp_eq t0 t1 lr).1) q,third_exp lp q,third_exp (lp.trans_le lr) q,
    exp_zero]
  exact Chord.add (chord_1 t0 t1 en) (exp_piece t0 t1 (extra_chord lp lr t0 t1 q (er q) v v'))

theorem chance_eq (a T : ℝ) : chance a T = 1-exp (-(T/lam*(lam*a))) := by
  have := lam_pos
  rw [chance,show T/lam*(lam*a)=T*a by field_simp,neg_mul]

theorem normalizerChord {T u v u' v' : ℝ}
    (lp : 0 < l) (lr : l ≤ r) (t0 : 0 ≤ t) (t1 : t ≤ 1)
    (tn : 0 ≤ T) (er : (r-l)^2/(4*l^2) ≤ e) (et : 0 < T → (r-l)^2 * lam^2/32 ≤ e)
    (left : Z l u v T ≤ exp w) (right : Z r u' v' T ≤ exp z) :
    Z (lerp t l r) (lerp t u u') (lerp t v v') T ≤ exp (lerp t w z+e) := by
  have p := mul_pos lam_pos lp
  have q := mul_le_mul_of_nonneg_left lr lam_pos.le
  have e0 : 0 ≤ e := le_trans (by positivity) er
  have er' : (lam*r-lam*l)^2/(4*(lam*l)^2) ≤ e := by
    have := lam_pos
    rw [show (lam*r-lam*l)^2/(4*(lam*l)^2) = (r-l)^2/(4*l^2) by field_simp]
    exact er
  have et' : 0 < T/lam → (lam*r-lam*l)^2/32 ≤ e := by
    intro h
    have ht := (div_pos_iff_of_pos_right lam_pos).mp h
    rw [show (lam*r-lam*l)^2/32 = (r-l)^2*lam^2/32 by ring]
    exact et ht
  apply Chord.bound t0 t1 _ left right
  simp only [Z,chance_eq,show lam*lerp t l r = lerp t (lam*l) (lam*r) by unfold lerp; ring]
  exact Chord.max t0 t1 (chord_first p q t0 t1 er' _ _ _ _)
    (Chord.max t0 t1 (chord_second p q t0 t1 er' _ _)
      (chord_third p q t0 t1 (div_nonneg tn lam_pos.le) e0 et' _ _))

#print axioms normalizerChord
end
end Aloha.Normal
