import PairTransfers

/-! Several groups, excluding exactly two pending groups. With a
single previous partner there is a closing. With several, a positive
one-point insertion also forces a closing. -/
namespace Aloha.Frame
open Geometry Finset Poisson Time Price Pricing Graph
open scoped Classical
noncomputable section

variable {P K : Type} [Fintype K] [Fintype P] {t : ℕ} {A : Frame P K t}
  {q r : Role P t} {i j : ℕ} {u v y d e : P} {z x : Multiset K}

variable {J I : Type} {W : Reference.Word K J I}

namespace Parts
variable (s : A.Parts z x) (w : A.Valid) (p : A.tape.Catalog t W)
  (c : A.tape.covered t z) {k l : K} (h : Time.Pair A.H t u v)
  (fr : Fresh A.H t v) (un : ¬Fresh A.H t u)


variable (rdy : ¬A.tape.ready t z) (n : 2 ≤ (A.tape.groups t z).card)

include s w h c fr un rdy
theorem past_multiple (a : Multiple A.H t u) : A.slotCost W ≤ Scalar.Ypast A.a A.n := by
  have e := s.no_pair w.2.1 c h.left h.right
  have r := restored_multiple (A:=A) h e a
  rw [mixed_identity w h fr un,bill_multiple w a (bill_new w h e),
    s.mixed_transfer w.2.1 h fr a,restored_mixed h fr,if_pos a,zero_add,add_zero]
  apply le_max_of_le_right
  by_cases q : A.insertion z u v = 0
  · rw [q,zero_add]
    exact le_max_of_le_left ((sub_le_self _ (gross_nonneg _ _ _)).trans r)
  apply le_max_of_le_right
  have l := s.missed_close w.2.1 h c fr (Tape.single_missing h.right q) rdy
  have b : Mixed A.H t := ⟨_,_,h,un,fr⟩
  exact sub_le_sub (add_le_add (insertion_le w z u v) r) (b.lower l A.lengths)

include n
theorem past_unique (a : ¬Multiple A.H t u) : A.slotCost W ≤ Scalar.Ypast A.a A.n := by
  have cl := s.several_close w.2.1 h c fr a n
  have y : Mixed A.H t := ⟨_,_,h,un,fr⟩
  have l : win ≤ A.grossAt := y.lower cl A.lengths
  have e := s.no_pair w.2.1 c h.left h.right
  rw [mixed_identity w h fr un,s.old_light w.2.1 h fr a rdy,add_zero,restored_mixed h fr,if_neg a]
  apply le_max_of_le_left
  rcases split_options w h e W with ⟨q,d,rfl,g,f⟩|⟨q,d,rfl,g,f⟩|g
  · have j : DD A.H t := ⟨_,_,h,d.reversible w,fr⟩
    have u : beta - gamma ≤ A.grossAt := j.lower cl A.lengths
    rw [g,f,add_zero]
    linarith only [u,Separate.cost_le (q:=q) w h]
  · have b : solo-win ≤ delta-beta+gamma := by norm_num [solo,win,beta,phi,Price.J,xi,delta,gamma]
    rw [g,f,add_zero]
    linarith only [b,l]
  have b : Price.W-win ≤ delta-beta+gamma := by
    norm_num [Price.W,lamR,mu,nu,L,L2,win,beta,phi,Price.J,xi,delta,gamma]
  rw [g,zero_add]
  linarith only [b,l,A.reserved_full u]

theorem past_mixed : A.slotCost W ≤ Scalar.Ypast A.a A.n := by
  by_cases t : Multiple A.H t u
  · exact s.past_multiple w c h fr un rdy t
  exact s.past_unique w c h fr un rdy n t

omit h fr un c rdy in
theorem past_single (g : Single A.H t u) : A.slotCost W ≤ psi-eta := by
  rw [s.several_single w g n]
  have b : 0 ≤ psi := by norm_num [psi]
  split <;> linarith

#print axioms past_mixed
#print axioms past_single
end Parts

end
end Aloha.Frame
