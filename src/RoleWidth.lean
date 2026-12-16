import JointCharges

/-! A common subregion of all old pair queries is a lower bound
on the width used by the second row, with the original atom weights. -/
namespace Aloha.Pricing
open Price Shape
noncomputable section

theorem hit0_anti {a b c h : ℝ} {n : Profile} (p : Scalar.Prices a h n)
    (ap : 0 < a) (bn : 0 ≤ b) (bc : b ≤ c) : hit0 a n c ≤ hit0 a n b := by
  have g := p.verified.basic
  unfold hit0
  apply hitAnti (b:=n.ads/a) (a:=n.ad/a) bn bc
  · exact p.slope0
  · exact p.slopeS.grow (le_add_of_nonneg_right (mul_nonneg g.ac_nn (div_nonneg bn ap.le)))
  · exact le_rfl
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right bc ap.le) g.ac_nn)
  · apply le_of_eq; ring
  · apply le_of_eq; ring

theorem hit0_nn (a : ℝ) (n : Profile) (b : ℝ) : 0 ≤ hit0 a n b := le_max_left _ _

end
end Aloha.Pricing
namespace Aloha.Frame
open Geometry Finset Poisson Time Price Pricing Graph
open scoped Classical
noncomputable section

variable {P K : Type} [Fintype K] [Fintype P] {t : ℕ} {A : Frame P K t}
  {q r : Role P t} {i j : ℕ} {u v y d e : P} {z x : Multiset K}

variable {J I : Type} {W : Reference.Word K J I}


variable {S : Finset K}

def shared (A : Frame P K t) (u : P) (S : Finset K) :=
  S ⊆ A.B ∧ ∀ i, i < t → ∀ d, Time.Pair A.H i u d → S ⊆ A.tape.ask i

omit [Fintype K] [Fintype P] in
theorem shared.sub {T : Finset K} (h : A.shared u S) (f : T ⊆ S) : A.shared u T :=
  ⟨f.trans h.1,fun i l d g => f.trans (h.2 i l d g)⟩

theorem role_width (w : A.Valid) (q : Role P t) :
    (A.data q).w = len A.w (A.tape.outer t (A.rest q) ∩ A.B) := by
  have E : (A.domain q).R ∩ A.B ∪ (A.domain q).E ∩ A.B = A.tape.outer t (A.rest q) ∩ A.B := by
    have g : (A.domain q).R ⊆ A.tape.outer t (A.rest q) := A.tape.rect_sub
    ext k
    simp only [domain,A.tape.rect_E,mem_union,mem_inter,mem_sdiff]
    have v : k ∈ (A.domain q).R → k ∈ A.tape.outer t (A.rest q) := fun h => g h
    unfold domain at v
    tauto
  rw [← len_part_of A.w (show A.tape.outer t (A.rest q) ∩ A.B ⊆ A.tape.U t from
    inter_subset_right.trans (A.tape.subset w.1)),← E,
    len_union _ ((A.domain q).disj.symm.mono inter_subset_left inter_subset_left)]
  rfl

namespace Separate
variable (a : A.Separate q) (w : A.Valid)
include a w

theorem width (r : A.shared q.a S) : len A.w S ≤ (A.data q).w := by
  rw [role_width w]
  apply len_le A.wn
  refine subset_inter ?_ r.1
  intro k m
  rw [A.tape.mem_outer]
  intro j u g
  have e : 2 ≤ arity A.H j := collision_arity.mp ((w.2.1.busy_iff u.1).mp u.2)
  rw [A.role_count a.1,g] at e
  have f : A.H j q.a := by_contra fun n => by rw [if_neg n] at e; split at e <;> omega
  have b : A.H j q.b := A.tape.mem_S.mp a.root.support _ u (by omega)
  apply r.2 j u.1 q.b _ m
  exact pair_of_two (by rw [A.role_count a.1,g,if_pos f,if_pos b]) f b a.1

theorem single_price (s : Single A.H t q.a) (r : A.shared q.a S) :
    A.secondAmount q ≤ hit0 A.a A.n (len A.w S) := by
  rw [secondAmount,s.arity]
  exact hit0_anti w.2.2.2 w.2.2.1 (len_nn A.wn S) (a.width w r)

omit a w in
theorem plain (p : Time.Pair A.H t q.a v) (e : A.kind q = Exterior.admissible) :
    A.secondAmount q = A.n.d1 := by
  rw [secondAmount,p.arity,e]
  rfl

theorem special (p : Time.Pair A.H t q.a v) (e : A.kind q = Exterior.special)
    (r : A.shared q.a S) : A.secondAmount q ≤ delta - A.n.sigma * len A.w S - A.n.bonus := by
  rw [secondAmount,p.arity,e]
  exact sub_le_sub (sub_le_sub_left (mul_le_mul_of_nonneg_left (a.width w r)
    w.2.2.2.verified.basic.sigma_nn) delta) (le_refl _)

#print axioms width
#print axioms single_price
end Separate

end
end Aloha.Frame
