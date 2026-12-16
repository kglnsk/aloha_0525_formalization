import WingPair

/-! On short queries the linear reduction for a wing survives the
positive part. On longer queries only monotonicity is required. -/
namespace Aloha.Scalar
open Price Pricing
noncomputable section

theorem wing_correction {a h b r : ℝ} {n : Profile} (p : Prices a h n)
    (rn : 0 ≤ r) (s : r+b ≤ a) :
    max (delta-rho-n.mix-n.sigma*(r+b)) 0 ≤
      max (delta-rho-n.mix-n.sigma*b) 0 - extra a n*r := by
  have v := le_max_left (delta-rho-n.mix-n.sigma*b) 0
  have e := p.verified.basic.sigma_nn
  by_cases q : a ≤ 13/20
  · have d := p.short
    rw [extra,if_pos q] at d ⊢
    exact max_le (by linarith only [v])
      (by linarith only [v,mul_le_mul_of_nonneg_left s e,d])
  rw [extra,if_neg q,zero_mul,sub_zero]
  exact max_le_max (by linarith only [mul_nonneg e rn]) le_rfl

end
end Aloha.Scalar

namespace Aloha.Frame
open Geometry Finset Poisson Time Price Pricing Graph
open scoped Classical
noncomputable section

variable {P K : Type} [Fintype K] [Fintype P] {t : ℕ} {A : Frame P K t}
  {q r : Role P t} {i j : ℕ} {u v y d e : P} {z x : Multiset K}

variable {J I : Type} {W : Reference.Word K J I}


namespace Parts
variable (s : A.Parts z x) (w : A.Valid) (p : A.tape.Catalog t W)
  {k l : K} (f : A.tape.ready t z) (g : A.tape.groups t z = {k,l})
  (h : Time.Pair A.H t u v) (b : A.loc v ∈ A.tape.wing t z k l)

variable (fr : Fresh A.H t v)
include s w f g h b fr

theorem wing_net :
    A.regularBill W u + A.restoredCost - A.grossAt ≤
      max (delta-rho-A.n.mix-A.n.sigma*len A.w (A.tape.insideSet t z l)) 0 := by
  obtain ⟨m,_,d,j,y⟩ := s.wing_old w f g h b
  have cl := s.several_close w.2.1 h f.1 fr m f.2.2.1.ge
  rcases split_options w h (s.no_pair w.2.1 f.1 h.left h.right) W with
    ⟨q,a,rfl,r,i⟩|⟨q,a,_,_⟩|r
  · have cc : DD A.H t := ⟨_,_,h,a.reversible w,fr⟩
    rw [r,restored_mixed h fr,i,add_zero,s.pending_withdrawal w.2.1 f cc cl]
    apply le_max_of_le_left
    linarith only [s.wing_order w f g b a h,w.2.2.2.verified.basic.mix_le]
  · exact False.elim (a.excludes_ready w s f)
  have v := s.shared_inside w.2.1 f.1 h.left m y
  rw [j] at v
  rw [r,zero_add]
  exact reserve_net w.2.2.2.verified.basic h fr cl v.1 v.2 A.lengths

include p
theorem wing_mixed :
    A.slotCost W ≤ insideFee A.a (A.span W z) (A.breadth z k l) (A.breadth z l k)
      (A.breadth z l k) A.n := by
  have e := s.wing_old w f g h b
  have q := g.trans (pair_comm k l)
  have a : len A.w (A.tape.insideSet t z l) ≤ A.a :=
    (len_le A.wn (A.tape.inside_sub _ _ _)).trans_eq (length_at w)
  have n := s.wing_net (W:=W) w f g h b fr
  rw [s.width_wing p f q] at a n
  have v := n.trans (Scalar.wing_correction w.2.2.2 (len_nn (part_nn A.wn _) _) a)
  have d := s.wing_charge w p f g u b
  rw [chi,doubleFee] at d
  rw [mixed_identity w h fr e.2.1,s.pair_short w.2.1 h fr e.1,if_neg e.1,insideFee,Scalar.Y0]
  linarith only [v,d]

#print axioms wing_net
#print axioms wing_mixed
end Parts

end
end Aloha.Frame
