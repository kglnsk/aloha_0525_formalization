import TripleCost

/-! Any excess on a triple forces three distinct exterior groups
and all three choices of the background point. -/
namespace Aloha.Tape
open Geometry Finset Poisson Time Price Pricing
open scoped Classical
noncomputable section

variable {K J I : Type} [Fintype K] {D : Tape K} {t : ℕ} {w : K → ℝ}
  {W : Reference.Word K J I} {x z : Multiset K} {d e k l : K} {n : Profile}

theorem triangle_groups (h : Groups.Triangle (imageSet (D.missed t z) x)) :
    3 ≤ (D.groups t z).card := by
  obtain ⟨a,b,c,ab,ac,bc,g⟩ := h
  have sub (e : Finset K) (m : e ∈ imageSet (D.missed t z) x) : e ⊆ D.groups t z := by
    have p : ∃ u ∈ x, D.missed t z u = e := by simpa [imageSet] using m
    obtain ⟨u,_,rfl⟩ := p
    exact D.groups_sub _ _ _
  have f := sub {a,b} (by rw [g]; simp)
  have q := sub {a,c} (by rw [g]; simp)
  have r : ({a,b,c} : Finset K) ⊆ D.groups t z := by
    simp only [insert_subset_iff,singleton_subset_iff] at f q ⊢
    tauto
  simpa [ab,ac,bc] using card_le_card r

end
end Aloha.Tape

namespace Aloha.Frame
open Geometry Finset Poisson Time Price Pricing Graph
open scoped Classical
noncomputable section

variable {P K : Type} [Fintype K] [Fintype P] {t : ℕ} {A : Frame P K t}
  {q r : Role P t} {i j : ℕ} {u v y d e : P} {z x : Multiset K}

variable {J I : Type} {W : Reference.Word K J I}


abbrev limit (A : Frame P K t) := Scalar.budget A.a A.n

namespace Parts
variable (s : A.Parts z x) (w : A.Valid) (c : A.tape.covered t z)
include s w c

theorem triple_excess (h : Time.Triple A.H t u v y) (a : A.limit < A.slotCost W) :
    Groups.Triangle (imageSet (A.tape.missed t z) x) ∧
    A.slotCost W ≤ beta + 3*A.n.G1/2 := by
  have n : ¬AnyFresh A.H t :=
    fun r => a.not_ge ((s.triple_some w c h r).trans w.2.2.2.cap1)
  have b := w.2.2.2.verified.basic
  rw [s.triple_none w c h n] at a ⊢
  have q : beta + A.n.G1 ≤ A.limit := w.2.2.2.cap2
  have g : A.n.G1 < A.crossFee := by linarith only [a,q]
  refine ⟨s.triple_all b h g,?_⟩
  rw [add_comm,crossFee,s.triple_full h]
  exact add_le_add le_rfl (Tape.triple_le b s.out h.left h.mid h.right _)

theorem triple_small (h : Time.Triple A.H t u v y) (r : (A.tape.groups t z).card ≤ 2) :
    A.slotCost W ≤ A.limit := by
  apply le_of_not_gt
  intro n
  exact (by omega : ¬3 ≤ (A.tape.groups t z).card)
    (Tape.triangle_groups (s.triple_excess w c h n).1)

#print axioms triple_excess
#print axioms triple_small
end Parts

end
end Aloha.Frame
