import ReplicaLaw

/-! Adding one packet can change the total reward of independent
bin scripts by at most twice the bound for a single bin. This
estimate is independent of the number of bins. -/
namespace Aloha.Access
open Finset Poisson
open scoped Classical
noncomputable section

variable {K L X : Type}

variable {I : Type} [Fintype I] [Fintype K] {f : Multiset K → ℝ} {D : ℝ}

omit [Fintype K] in
theorem together_diff (b : ∀ x, |f x| ≤ D) (a : I × K) (z : Multiset (I × K)) :
    |together I f (a ::ₘ z) - together I f z| ≤ 2*D := by
  rw [together,together,← sum_sub_distrib,sum_eq_single a.1]
  · refine (abs_sub _ _).trans ?_
    linarith only [b ((a ::ₘ z).filterMap (bin a.1)),b (z.filterMap (bin a.1))]
  · intro j _ h
    rw [Multiset.filterMap_cons_none a z (show bin j a = none from if_neg (Ne.symm h)),sub_self]
  simp

theorem draw_diff {q : K → ℝ} (qn : 0 ≤ q) (qt : size q = 1)
    (b : ∀ i x, |f (i ::ₘ x) - f x| ≤ D) (n : ℕ) :
    |draw q (n+1) f - draw q n f| ≤ D := by
  have t (i : K) :
      draw q n (fun x => f (i ::ₘ x)) - draw q n f =
        draw q n (fun x => f (i ::ₘ x) - f x) := by
    have e := draw_add q n (fun x => f (i ::ₘ x)) (fun x => (-1) * f x)
    rw [draw_mul] at e
    simpa only [neg_one_mul,sub_eq_add_neg] using e.symm
  have e : draw q (n+1) f - draw q n f =
      ∑ i, q i * draw q n (fun x => f (i ::ₘ x) - f x) := by
    simp_rw [← t,mul_sub,sum_sub_distrib,← sum_mul,show (∑ i, q i) = 1 from qt,one_mul,draw]
  rw [e]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ i, q i * D := sum_le_sum fun i _ => by
      rw [abs_mul,abs_of_nonneg (qn i)]
      exact mul_le_mul_of_nonneg_left (draw_bound qn qt (b i) n) (qn i)
    _ = D := by rw [← sum_mul,show (∑ i, q i) = 1 from qt,one_mul]

theorem nat_variation {g : ℕ → ℝ} (b : ∀ n, |g (n+1) - g n| ≤ D) (n m : ℕ) :
    |g n - g m| ≤ D * |(n:ℝ) - m| := by
  have p (i j : ℕ) (u : i ≤ j) : |g j - g i| ≤ D * |(j:ℝ) - i| := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr u) : (0:ℝ) ≤ j - (i:ℝ))]
    induction j, u using Nat.le_induction with
    | base => simp
    | succ j _ ih =>
      have t := abs_add_le (g (j+1) - g j) (g j - g i)
      rw [sub_add_sub_cancel] at t
      rw [Nat.cast_succ]
      linarith only [t,ih,b j]
  rcases le_total m n with h|h
  · exact p m n h
  rw [abs_sub_comm,abs_sub_comm (n:ℝ)]
  exact p n m h

/-- Normalizing the intensity and mixing the iid samples over the
Poisson total recovers the original point process. -/
theorem draw_mix {w q : K → ℝ} (wn : 0 ≤ w) (e : ∀ k, w k = size w * q k)
    (f : Multiset K → ℝ) :
    avg w (fun x => draw q x.card f) = avg w f := by
  have u (n : ℕ) (g : Multiset K → ℝ) : draw w n g = size w ^ n * draw q n g := by
    induction n generalizing g with
    | zero => simp [draw]
    | succ n ih =>
      rw [draw,draw,pow_succ,mul_sum]
      apply sum_congr rfl
      intro k _
      rw [ih,e k]
      ring
  unfold avg U
  congr 1
  apply tsum_congr
  intro n
  rw [fixed_count wn (fun i => draw q i f),draw_vol,u,coeff]
  ring

theorem normalized {w : K → ℝ} (h : 0 < size w) (wn : 0 ≤ w) :
    ∃ q : K → ℝ, 0 ≤ q ∧ size q = 1 ∧ ∀ k, w k = size w * q k := by
  refine ⟨fun k => w k / size w,fun k => div_nonneg (wn k) h.le,?_,?_⟩
  · rw [size,← sum_div]; exact div_self h.ne'
  · intro k; exact (mul_div_cancel₀ _ h.ne').symm

#print axioms draw_mix
end
end Aloha.Access
