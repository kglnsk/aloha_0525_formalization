import MoreGroups

/-! Payment at a mixed pair. When all the groups are pending the
marked third point is pending too, including a third point from an
earlier closing than the one used to establish existence. -/
namespace Aloha.Time
open Finset Price
open scoped Classical
noncomputable section

variable {P : Type} {H : History P} {t : ℕ}

theorem DD.lower (b : DD H t) (r : (closings H t).Nonempty) (A : ℕ → ℝ) :
    beta-gamma ≤ gross H A t := by
  obtain ⟨_,m⟩ := r
  obtain ⟨_,_,_,_,u⟩ := b.close_exists (mem_closings.mp m)
  rw [u.gross]
  split <;> norm_num [beta,gamma,rho]

theorem Mixed.lower (b : Mixed H t) (r : (closings H t).Nonempty) (A : ℕ → ℝ) :
    win ≤ Time.gross H A t := by
  by_cases d : DD H t
  · exact (by norm_num [win,beta,gamma,phi,J,xi,delta] : win ≤ beta-gamma).trans (d.lower r A)
  rw [b.gross d]
  exact le_mul_of_one_le_left Frame.win_pos.le (by exact_mod_cast (show 1 ≤ (closings H t).card from card_pos.mpr r))

end
end Aloha.Time
namespace Aloha.Frame
open Geometry Finset Poisson Time Price Pricing Graph
open scoped Classical
noncomputable section

variable {P K : Type} [Fintype K] [Fintype P] {t : ℕ} {A : Frame P K t}
  {q r : Role P t} {i j : ℕ} {u v y d e : P} {z x : Multiset K}

variable {J I : Type} {W : Reference.Word K J I}


namespace Parts

theorem pending_withdrawal (s : A.Parts z x) (m : A.tape.Matches t A.z)
    (r : A.tape.ready t z) (d : DD A.H t) (a : (closings A.H t).Nonempty) :
    A.grossAt = rho := by
  obtain ⟨_,g⟩ := a
  obtain ⟨_,_,_,e,b⟩ := d.close_exists (mem_closings.mp g)
  have f : ¬Delivered A.H t e := m.pending_iff.mp
    (r.2.2.2 _ (s.triple_group m b.pair b.cl.lt b.tr))
  rw [grossAt,b.gross,if_neg (fun p => f p.2)]

theorem pair_short (s : A.Parts z x) (m : A.tape.Matches t A.z) (h : Time.Pair A.H t u v)
    (fr : Fresh A.H t v) (q : ¬Multiple A.H t u) :
    A.crossFee = 2*A.tape.crossPair t A.w A.n (A.loc u) (A.loc v) z := by
  have a : A.tape.crossSingle t A.w A.n (A.loc u) (A.loc v ::ₘ z) = 0 :=
    by_contra fun a => q (s.single_old m h a).1
  have b : A.tape.crossSingle t A.w A.n (A.loc v) (A.loc u ::ₘ z) = 0 :=
    by_contra fun a => (s.single_old m h.flip a).1.notFresh fr
  rw [crossFee,s.pair_full h,Tape.pair_cross s.out,a,b,add_zero,add_zero]

theorem mixed_identity (w : A.Valid)
    (h : Time.Pair A.H t u v) (fr : Fresh A.H t v) (un : ¬Fresh A.H t u) :
    A.slotCost W = A.regularBill W u + A.crossFee + A.restoredCost +
      (if Multiple A.H t u then 0 else eta) - A.grossAt := by
  rw [pair_cost w h,bill_fresh fr,counterFee,h.mixed_charge fr un,add_zero]

#print axioms pending_withdrawal
#print axioms pair_short
end Parts

end
end Aloha.Frame
