import MatchLabels

/-! When both positions are in E, one distinct closing per group
already suffices for all three required withdrawal bounds. -/
namespace Aloha.Frame
open Geometry Finset Poisson Time Price Pricing Graph
open scoped Classical
noncomputable section

variable {P K : Type} [Fintype K] [Fintype P] {t : ℕ} {A : Frame P K t}
  {q r : A.Player}

variable {z x : Multiset K} {u v y d e : P} {k l r' : K} {i : ℕ}

variable {J I : Type} {W : Reference.Word K J I}
namespace Parts
variable (s : A.Parts z x)
variable (w : A.Valid) (p : A.tape.Catalog t W)
variable (c : A.tape.covered t z)
include s w p c


theorem joint_cost (g : x = k ::ₘ {l}) (a : k ∈ (W.window z).E) (b : l ∈ (W.window z).E) :
    A.slotCost W = 2*A.tape.crossPair t A.w A.n k l z - A.grossAt ∧
    UU A.H t ∧ (A.tape.groups t z).card ≤ (closings A.H t).card := by
  obtain ⟨u,v,h,rfl,rfl⟩ := s.find_pair g
  have f := (s.pair_fresh w.2.1 p h).mpr b
  have e := (s.pair_fresh w.2.1 p h.flip).mpr a
  refine ⟨?_,⟨u,v,h,f,e⟩,s.both_fresh w.2.1 h c f e⟩
  rw [free_pair w h f e,crossFee,s.pair_full h,Tape.pair_cross s.out,
    p.single_zero s.out h.right b,p.single_zero s.out h.left a,add_zero,add_zero]

theorem joint_one (g : x = k ::ₘ {l}) (a : k ∈ (W.window z).E) (b : l ∈ (W.window z).E)
    (n : 1 ≤ (A.tape.groups t z).card) (q : ¬A.tape.ready t z) : A.slotCost W + beta ≤ 0 := by
  obtain ⟨u,v,h⟩ := s.joint_cost w p c g a b
  obtain ⟨i,m⟩ := card_pos.mp (lt_of_lt_of_le Nat.zero_lt_one (n.trans h))
  rw [u,Tape.blank_pair q,mul_zero,zero_sub]
  have d : beta ≤ A.grossAt := v.one (mem_closings.mp m) _
  linarith only [d]

theorem joint_several (g : x = k ::ₘ {l}) (a : k ∈ (W.window z).E) (b : l ∈ (W.window z).E)
    (n : 2 ≤ (A.tape.groups t z).card) :
    A.slotCost W + beta ≤ 2*A.tape.crossPair t A.w A.n k l z-beta ∧
      (3 ≤ (A.tape.groups t z).card → A.slotCost W + beta ≤ -beta-beta') := by
  obtain ⟨u,v,h⟩ := s.joint_cost w p c g a b
  rw [u,grossAt,v.gross,min_eq_right (n.trans h),Nat.cast_ofNat]
  have nn : 0 ≤ beta' := by norm_num [beta',beta,Price.J,xi,delta]
  constructor
  · have a := mul_nonneg (Nat.cast_nonneg (α:=ℝ) ((closings A.H t).card-2)) nn
    linarith only [a]
  intro d
  have e : ¬A.tape.ready t z := fun a => by have := a.2.2.1; omega
  have r : 1 ≤ (((closings A.H t).card-2 : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ (closings A.H t).card - 2 by omega)
  rw [Tape.blank_pair e]
  linarith only [mul_le_mul_of_nonneg_right r nn]

theorem joint_ready {d e : K} (g : x = k ::ₘ {l}) (a : k ∈ (W.window z).E)
    (b : l ∈ (W.window z).E) (u : A.tape.ready t z) (v : A.tape.groups t z = {d,e}) :
    A.slotCost W + beta ≤ 2*A.tape.rate t A.w A.n z d e - beta := by
  have m := (s.joint_several w p c g a b u.2.2.1.ge).1
  obtain ⟨_,_,h,rfl,rfl⟩ := s.find_pair g
  rwa [p.two_rates s.out u v (show 0 < len A.w A.B by rw [length_at w]; exact w.2.2.1)
    A.wn w.2.2.2.verified.basic a b h.left h.right] at m

#print axioms joint_one
#print axioms joint_several
#print axioms joint_ready
end Parts

end
end Aloha.Frame
