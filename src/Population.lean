import PathBound

/-! Average over assignments at one fixed population size. The
factorial counts all orderings, including repeated positions. Only
unlabelled bounded functions will enter the infinite series. -/
namespace Aloha.Reference.Tree
open Finset Poisson Time Price
open scoped Classical
noncomputable section

variable {K J I X : Type} [Fintype K] [Schedule] {w : K → ℝ} {wn : 0 ≤ w}
  {D : Tape K} {W : Word K J I} {S : Finset K} {t : ℕ}
  {T L B R : Tree K} {x : Multiset K}
variable {n : ℕ}

abbrev atRoot (w : K → ℝ) (T : Tree K) :=
  T.rawExcess w (Word.empty K) (Tape.start K) 0

def allowance (wn : 0 ≤ w) (T : Tree K) (n : ℕ) (x : Multiset K) :=
  T.total wn (Word.empty K) (Tape.start K) 0 x +
    tailRate * (n * (1 - T.finished x))

theorem at_root {P : Type} [Fintype P] {loc : P → K} (wn : 0 ≤ w)
    (h : T.legal w actualWeights (Word.empty K)) (d : T.atMost n)
    (l : lives w (cloud univ loc)) :
    T.atRoot w (cloud univ loc) ≤ T.allowance wn n (cloud univ loc) +
      T.flow wn (Word.empty K) (Tape.start K) 0 loc := by
  have a := path_bound wn (Tape.initial_prefix K) h d (empty_true _) l
  rw [Tape.state_zero,add_zero,Nat.zero_add,add_right_comm] at a
  exact a

theorem by_population (wn : 0 ≤ w) (h : T.legal w actualWeights (Word.empty K))
    (d : T.atMost n) (m : ℕ) : vol w m (T.atRoot w) ≤ vol w m (T.allowance wn n) := by
  rw [ordered_vol,ordered_vol]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have f : (∑ loc : Fin m → K, iid w loc *
      T.flow wn (Word.empty K) (Tape.start K) 0 loc) ≤ 0 := by
    convert root_flow (Fin m) wn h using 3
  refine le_trans ?_ (add_le_of_nonpos_right f)
  rw [← sum_add_distrib]
  refine sum_le_sum fun loc _ => ?_
  by_cases a : iid w loc = 0
  · simp [a]
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (at_root wn h d (iid_lives a)) (iid_nn wn loc)

omit [Schedule] [Fintype K] in
theorem finished_bdd (T : Tree K) : Bdd T.finished := T.path_bdd 0 1

theorem allowance_bdd (wn : 0 ≤ w) (h : T.legal w actualWeights (Word.empty K)) (n : ℕ) :
    Bdd (T.allowance wn n) :=
  (total_bdd wn (Tape.initial_prefix K) h).add
    ((bdd_const _).mul ((bdd_const _).mul ((bdd_const _).sub T.finished_bdd)))

theorem population_mean (wn : 0 ≤ w) (h : T.legal w actualWeights (Word.empty K))
    (d : T.atMost n) : (Word.empty K).integral w (T.atRoot w) ≤
      (Word.empty K).integral w (T.allowance wn n) := by
  rw [Word.initial,Word.initial]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  exact (Poisson.summable wn (rawExcess_bdd (Tape.initial_prefix K) h)).tsum_le_tsum
    (by_population wn h d) (Poisson.summable wn (allowance_bdd wn h n))

#print axioms by_population
#print axioms population_mean
end
end Aloha.Reference.Tree
