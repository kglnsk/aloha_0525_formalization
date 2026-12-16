import PastCost

/-! Distribute all new-pair payments between the two participants.
The matching discount and the two-point transfer are paid only once. -/
namespace Aloha.Frame
open Geometry Finset Poisson Time Price Pricing Graph
open scoped Classical
noncomputable section

variable {P K : Type} [Fintype K] [Fintype P] {t : ℕ} {A : Frame P K t}
  {q r : Role P t} {i j : ℕ} {u v y d e : P} {z x : Multiset K}

variable {J I : Type} {W : Reference.Word K J I}


def sideCost (A : Frame P K t) (W : Reference.Word K J I) (z : Multiset K) (u v : P) :=
  A.regularBill W u + A.reserved u + A.insertion z u v +
    (if NewPartner A.H t u then eta else 0)

def splitRole (A : Frame P K t) (u : P) := ∃ q, A.Separate q ∧ q.a = u

namespace Parts
variable (s : A.Parts z x) (w : A.Valid) (c : A.tape.covered t z)
  (h : Time.Pair A.H t u v)
include s w c h

theorem sides : A.slotCost W = A.sideCost W z u v + A.sideCost W z v u + A.doubleFee z u v -
    (if NewPartner A.H t u ∧ NewPartner A.H t v then psi else 0) - A.grossAt := by
  have e := s.no_pair w.2.1 c h.left h.right
  rw [pair_cost w h,s.transfers h,restored_new h e,counterFee,h.charge,sideCost,sideCost]
  ring

theorem side_large (n : Multiple A.H t u) :
    A.sideCost W z u v ≤ A.a*A.n.G1/2+lamR := by
  have e := s.no_pair w.2.1 c h.left h.right
  rw [sideCost,bill_multiple w n (bill_new w h e),if_neg (fun a => (h.second.mp a).2.1 n),
    add_zero,zero_add,add_comm]
  exact add_le_add (insertion_le w z u v) (restored_multiple h e n)

theorem side_small (a : ¬Fresh A.H t u) (n : ¬Multiple A.H t u) :
    A.sideCost W z u v ≤ delta+eta ∧
      (¬A.splitRole u → A.sideCost W z u v ≤ delta+eta-2*Price.J) := by
  have e := s.no_pair w.2.1 c h.left h.right
  rw [sideCost,s.no_insertion w.2.1 h n,add_zero,if_pos (h.second.mpr ⟨a,n,e⟩)]
  rcases split_options w h e W with ⟨q,d,rfl,g,f⟩|⟨q,_,rfl,g,f⟩|g
  · rw [g,f,add_zero]
    exact ⟨add_le_add_left (Separate.cost_le (q:=q) w h) _,fun m => False.elim (m ⟨q,d,rfl⟩)⟩
  · rw [g,f]
    norm_num [solo,delta,Price.J,xi,eta]
  have b : Price.W ≤ delta-2*Price.J := by norm_num [Price.W,lamR,mu,nu,L,L2,phi,Price.J,xi,delta]
  have j : 0 ≤ Price.J := by norm_num [Price.J,xi,delta]
  rw [g,zero_add]
  constructor
  · linarith only [A.reserved_full u,b,j]
  · intro _
    linarith only [A.reserved_full u,b]

#print axioms sides
#print axioms side_large
#print axioms side_small
end Parts

end
end Aloha.Frame
