import PrefixBalance

/-! Assets are fixed by the strict prefix. To compute losses we also
need the current query, but its stored public flag does not enter. -/
namespace Aloha.Tape
open Geometry Finset Poisson Time Price Pricing
open scoped Classical
noncomputable section

variable {K J I : Type} [Fintype K] {D : Tape K} {t : ℕ} {w : K → ℝ}
  {W : Reference.Word K J I} {x z : Multiset K} {d e k l : K} {n : Profile}

variable {E F : Tape K} {i j : ℕ} {S : Finset K} {b : Prop}

namespace Agrees
variable (a : D.Agrees E t)
include a

omit [Fintype K] in
theorem origin_fwd (p : D.origin t i x) : E.origin t i x := by
  refine ⟨(a.seen _).mp p.1,?_,?_⟩
  · rw [← a.ask _ p.1.1]
    exact p.2.1
  intro j l r
  rw [← a.ask _ r.1]
  exact p.2.2 _ l ((a.seen _).mpr r)

omit [Fintype K] in
theorem origin : D.origin t i x ↔ E.origin t i x := ⟨a.origin_fwd,a.symm.origin_fwd⟩

theorem prior (x : Multiset K) : D.prior t x = E.prior t x := by
  rw [Tape.prior,Tape.prior,a.region,a.journal]

theorem rect (i : ℕ) (x : Multiset K) : D.rect t i x = E.rect t i x := by
  simp only [Tape.rect,a.prior,restOf,a.region]

theorem active : D.active t i k l x ↔ E.active t i k l x := by
  simp only [Tape.active,a.pending,a.prior,restOf,a.region]

theorem soloSet (i : ℕ) (x : Multiset K) : D.soloSet t i x = E.soloSet t i x := by
  rw [Tape.soloSet,Tape.soloSet,a.rect,a.region]

theorem alone : D.alone t i k l x ↔ E.alone t i k l x := by
  simp only [Tape.alone,anchor,a.origin,a.rect,a.pending,a.soloSet]

theorem assets (w : K → ℝ) (x : Multiset K) : D.assets t w x = E.assets t w x := by
  have v (i : ℕ) : D.valueAt t i w = E.valueAt t i w := by
    funext k l y
    simp only [valueAt,a.active,a.rect,a.region]
  have s (i : ℕ) : D.soloValue t i w = E.soloValue t i w := by
    funext k l y
    simp only [soloValue,a.alone,a.soloSet]
  simp only [Tape.assets,capital,survivors,v,s]

theorem debit (r : D.ask t = E.ask t) (w : K → ℝ) (x : Multiset K) :
    D.debit t w x = E.debit t w x := by
  simp only [Tape.debit,lossAt,a.region,a.journal,r]

theorem soloDebit (r : D.ask t = E.ask t) (w : K → ℝ) (x : Multiset K) :
    D.soloDebit t w x = E.soloDebit t w x := by
  have s (i : ℕ) : D.soloLoss t i w = E.soloLoss t i w := by
    funext k l y
    simp only [soloLoss,a.alone,a.soloSet,r]
  simp only [Tape.soloDebit,s]

#print axioms assets
#print axioms soloDebit
end Agrees

end
end Aloha.Tape
