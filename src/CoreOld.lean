import CorePrices

/-! The three bounds for a triple when some old query has no
exterior participant. They are stated before subtracting the budget. -/
namespace Aloha.Frame
open Geometry Finset Poisson Time Price Pricing Graph
open scoped Classical
noncomputable section

variable {P K : Type} [Fintype K] [Fintype P] {t : ℕ} {A : Frame P K t}
  {q r : Role P t} {i j : ℕ} {u v y d e : P} {z x : Multiset K}

variable {J I : Type} {W : Reference.Word K J I}


namespace Parts

theorem old_triple_cost (s : A.Parts z x) (w : A.Valid) (p : A.tape.Catalog t W)
    (o : (W.window z).emptyOld) (r : x.card = 3) : A.slotCost W ≤
      if Poisson.count (W.window z).core x = 3 then upper A.a
      else if Poisson.count (W.window z).core x = 2 then
        Scalar.F1 A.n + (Scalar.F1p A.n - Scalar.F1 A.n) *
          ind (W.window z).accepts (x.filter (· ∈ (W.window z).core))
      else A.limit := by
  have c := s.ar.trans r
  obtain ⟨_,_,_,h⟩ := of_three c
  have n : ¬A.tape.covered t z := fun a => (p.covered s.out).mpr a o
  rw [triple_cost w h,crossFee,s.no_cover n,add_zero]
  split
  · next e =>
      rw [s.joined_zero w p c e,zero_add]
      exact allocation_le w
  next e =>
    split
    · next q =>
        have a := joined_le w c
        rw [s.allocated_pair w p c e,ind,← s.feasible_pair w p c q,Scalar.F1,Scalar.F1p]
        split <;> linarith only [a]
    next q =>
      rw [s.allocated_pair w p c e]
      have m := s.joined_half w p c q
      have g : A.n.C1 + A.n.G1 + cfree + cfree ≤ 2*A.limit := w.2.2.2.triple
      have b : cold ≤ cfree := by norm_num [cold,cfree,Price.J,xi,delta,phi]
      split <;> linarith only [m,g,b]

#print axioms old_triple_cost
end Parts

end
end Aloha.Frame
