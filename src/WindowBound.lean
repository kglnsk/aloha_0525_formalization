import OldWindow
import PastWindow

/-! The scalar estimates cover every window, every exterior and
every nonnegative atom measure. Only pointwise hypotheses on the
adjusted excess remain. No condition concerns its mean. -/
namespace Aloha.Window
open Geometry Finset Poisson Price Pricing Scalar
open scoped Classical
noncomputable section

variable {K I : Type} [Fintype K] (P : Window K I) {w : K → ℝ} {a : ℝ} {n : Profile}
  {f : Multiset K → ℝ}

theorem budget_le (ap : 0 < a) (n : Profile) : budget a n ≤ M := by
  apply sub_le_self
  apply mul_nonneg (by norm_num [omegaP])
  exact add_nonneg (Real.log_nonneg (Normal.one_le_Z ap (Normal.clock_nn _)))
    (by unfold Normal.payment; positivity)

def Essential (w : K → ℝ) (f : Multiset K → ℝ) (a b h : ℝ) (n : Profile) :=
  P.OneCap w f a b h n ∨ P.PastCap w f a b h n ∨ ∃ D R, P.TwoCap w D R f a b h n

/-- All four clauses are bounds on individual configurations.
The same profile prices every exterior of a query. -/
structure Caps (w : K → ℝ) (f : Multiset K → ℝ) (n : Profile) : Prop where
  null : size w = 0 → P.unrestricted → f 0 ≤ 0
  free : 0 < size w → P.unrestricted → FreeCap w f (size w) (budget (size w) n) n
  old : 0 < size w → P.emptyOld → P.OldCap w f (size w) (budget (size w) n) n
  essential : 0 < size w → ¬P.unrestricted → ¬P.emptyOld →
    P.Essential w f (size w) (len w P.E) (budget (size w) n) n

theorem estimate (wn : 0 ≤ w) (bf : Bdd f) (p : 0 < size w → Tests (size w) n)
    (cap : P.Caps w f n) : U w (P.net fun x => f x-P.born w x) ≤ 0 := by
  rcases (size_nn wn).eq_or_lt with z|ap
  · exact P.null_window wn z.symm bf (cap.null z.symm)
  have s := p ap
  by_cases u : P.unrestricted
  · exact P.free_window wn rfl bf s u (cap.free ap u)
  by_cases v : P.emptyOld
  · exact P.old_window wn rfl bf v (cap.old ap v) s.prices
  have m := s.mixed _ (len_nn wn P.E) (len_size wn P.E)
  rcases cap.essential ap u v with g|g|⟨D,R,g⟩
  · exact P.first_case wn ap rfl rfl s.prices m bf g
  · exact P.past_case wn ap rfl rfl s.prices (budget_le ap _) m bf g
  · exact P.two_case wn ap rfl rfl s.prices m bf g

#print axioms estimate
end
end Aloha.Window
