import OneMixed

/-! The disjunction in the one-group test is chosen once for the
singleton and every mixed pair through that singleton. -/
namespace Aloha.Tape
open Geometry Finset Poisson Time Price Pricing
open scoped Classical
noncomputable section

variable {K J I : Type} [Fintype K] {D : Tape K} {t : ℕ} {w : K → ℝ}
  {W : Reference.Word K J I} {x z : Multiset K} {d e k l : K} {n : Profile}


omit [Fintype K] in
theorem line_choice {f : Multiset K → ℝ} {a b h : ℝ} {E : Finset K}
    (s : f {k} ≤ singleBase a b h n + D.oneFee t z k d a b n)
    (m : ∀ l ∉ E, w l ≠ 0 → f (k ::ₘ {l}) + h ≤ D.mixedFee t z k d b n + eta) :
    OneLine w E f a b h n k := by
  by_cases u : D.pending t d
  · rw [oneFee,if_pos u] at s
    by_cases v : D.preferReserve t z k d b n
    · rw [if_pos v] at s
      exact .inr (.inr ⟨s,fun l e g => by simpa [mixedFee,u,v] using m l e g⟩)
    rw [if_neg v] at s
    exact .inl ⟨s,fun l e g => by simpa [mixedFee,u,v] using m l e g⟩
  rw [oneFee,if_neg u] at s
  exact .inr (.inl ⟨s,fun l e g => by simpa [mixedFee,u] using m l e g⟩)

#print axioms line_choice

end
end Aloha.Tape
