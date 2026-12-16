import PoissonMean
namespace Aloha.Reference
open Finset Poisson Real Price Normal
open scoped Classical
noncomputable section

variable {K J I : Type} [Fintype K] [Fintype J] [Fintype I] {w : K → ℝ} {P : Word K J I}

namespace Word
def delivered (w : K → ℝ) (P : Word K J I) := (Fintype.card J:ℝ)*P.probability w
def info (w : K → ℝ) (P : Word K J I) := P.integral w (P.information w)
def value (w : K → ℝ) (P : Word K J I) := P.integral w (P.score w)

omit [Fintype J] [Fintype I] in
theorem probability_nn (P : Word K J I) (wn : 0 ≤ w) : 0 ≤ P.probability w :=
  P.integral_nonneg w wn (fun _ => zero_le_one)

omit [Fintype I] in
theorem gap_at_completion (s : P.Separated) (h : P.Over w) (wn : 0 ≤ w) (L : ℕ) :
    L*P.probability w-P.delivered w ≤ P.integral w (gap L) := by
  have e : P.integral w (gap L) = P.integral w (fun _ => deficit L (Fintype.card J)) := by
    unfold integral
    rw [actual s h wn (gap_bdd _), actual s h wn (bdd_const _)]
    simp [gap,Multiset.card_sum]
  rw [e,integral_const,delivered,← sub_mul]
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (P.probability_nn wn)

theorem identity (P : Word K J I) (wn : 0 ≤ w) :
    (1-(lam-1)*size w)*P.probability w + log lam*P.delivered w + P.info w =
    P.contribution w := by
  change _ = P.integral w (fun x => 1+offset w J+P.information w x)
  rw [integral_plus _ _ wn (bdd_const _) (P.bounded _),integral_const,offset,delivered,info]
  ring

theorem cost (s : P.Separated) (h : P.Over w) (wn : 0 ≤ w) :
    P.value w = (1+omegaP*kappa-alpha)*P.delivered w +
      alpha*size w*P.probability w-omegaP*P.info w := by
  unfold value score
  have l := P.bounded w
  simp only [all_cleared w s h,sub_eq_add_neg,← neg_mul]
  rw [integral_plus _ _ wn (bdd_const _) ((bdd_const _).mul l),integral_const,integral_scale,
    delivered,info]
  ring
end Word

namespace Tree

theorem compare (w : K → ℝ) (W : Weights) (t : Tree K) (g f : Payoff K)
    (h : ∀ {U V : Type} [Fintype U] [Fintype V] (L : Word K U V),
      L.Separated → L.Over w → g L ≤ f L)
    (s : P.Separated) (legal : t.legal w W P) : t.collect w W g P ≤ t.collect w W f P := by
  induction t generalizing J I with
  | omitLeaf => exact le_rfl
  | done => exact h P s legal
  | ask S l m r il im ir =>
    rw [Tree.legal] at legal
    obtain ⟨q,a,b,c⟩ := legal
    exact add_le_add (add_le_add (il (P.sep_idle _ s q) a)
      (im (P.sep_success _ s q) b)) (ir (P:=P.collide S (-W.z (size (part w S)))) s c)

theorem mono (w : K → ℝ) (W : Weights) {t : Tree K}
    (l : t.legal w W (Word.empty K)) (g f : Payoff K)
    (h : ∀ {U V : Type} [Fintype U] [Fintype V] (L : Word K U V),
      L.Separated → L.Over w → g L ≤ f L) : t.run w W g ≤ t.run w W f :=
  t.compare w W g f h (Word.empty_sep K) l

theorem linear (w : K → ℝ) (W : Weights) (t : Tree K)
    (a b : ℝ) (g f : Payoff K) :
    t.run w W (fun P => a*g P+b*f P) = a*t.run w W g+b*t.run w W f := by
  suffices h : ∀ {J I : Type} [Fintype J] [Fintype I] (P : Word K J I),
      t.collect w W (fun Q => a*g Q+b*f Q) P = a*t.collect w W g P+b*t.collect w W f P from
    h (Word.empty K)
  induction t with
  | omitLeaf => intros; simp [collect]
  | done => intros; rfl
  | ask S l m r il im ir =>
    intros
    rw [collect,collect,collect,il,im,ir]
    ring

theorem add (w : K → ℝ) (W : Weights) (t : Tree K) (g f : Payoff K) :
    t.run w W (fun P => g P+f P) = t.run w W g+t.run w W f := by
  simpa only [one_mul] using linear w W t 1 1 g f

theorem scale (w : K → ℝ) (W : Weights) (t : Tree K) (a : ℝ) (g : Payoff K) :
    t.run w W (fun P => a*g P) = a*t.run w W g := by
  simpa only [zero_mul,add_zero] using linear w W t a 0 g g

end Tree
end
end Aloha.Reference
