import InteriorFree

/-! A final deposit needs an exterior partner on at least one side.
The side with that partner never receives the first-row payment.
Charge a full deposit allowance to each such side. -/
namespace Aloha.Frame
open Geometry Finset Poisson Time Price Pricing Graph
open scoped Classical
noncomputable section

variable {P K : Type} [Fintype K] [Fintype P] {t : ℕ} {A : Frame P K t}
  {q r : Role P t} {i j : ℕ} {u v y d e : P} {z x : Multiset K}

variable {J I : Type} {W : Reference.Word K J I}


def outsideMate (A : Frame P K t) (u : P) := ∃ d, Earlier A.H t u d ∧ ¬A.H t d

def margin (A : Frame P K t) (u : P) :=
  if A.outsideMate u then (delta-beta)*L else 0

omit [Fintype K] [Fintype P] in
theorem margin_nn (A : Frame P K t) (u : P) : 0 ≤ A.margin u := by
  unfold margin
  split <;> norm_num [delta,beta,L]

omit [Fintype K] [Fintype P] in
theorem last_margin (h : Time.Pair A.H t u v) : A.lastBill ≤ A.margin u + A.margin v := by
  unfold lastBill
  split
  · next g =>
      obtain ⟨_,_,d,p,_,e,n⟩ := g
      rcases h.same p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact le_add_of_le_of_nonneg (le_of_eq (if_pos (show A.outsideMate _ from ⟨d,e,n⟩)).symm)
          (margin_nn _ _)
      exact le_add_of_nonneg_of_le (margin_nn _ _)
        (le_of_eq (if_pos (show A.outsideMate _ from ⟨d,e,n⟩)).symm)
  exact add_nonneg (margin_nn _ _) (margin_nn _ _)

theorem no_extra (h : ¬A.outsideMate u) : A.extraBill u = 0 :=
  Role.per_off _ _ _ (fun _ q e => h (e ▸ q.outside))

theorem extra_le (w : A.Valid) (u : P) : A.extraBill u ≤ delta*Matrix.tauMax := by
  have b := Matrix.tiltRange (show (0:ℝ) ≤ 0 by norm_num) (by norm_num)
  exact Role.per_le _ _ _ (mul_nonneg (by norm_num [delta]) (b.1.trans b.2))
    (fun _ _ q r => q.unique w r) (fun _ _ _ => le_rfl)

theorem repeat_side (w : A.Valid) (h : Time.Pair A.H t u v) (g : Earlier A.H t u v) :
    A.regularBill W u + A.reserved u + A.margin u ≤ Scalar.F0 A.n / 2 := by
  have b := w.2.2.2.verified.basic
  rw [bill_repeat w h g]
  by_cases a : A.outsideMate u
  · have l : A.joined u = 0 := Role.per_off _ _ _
      (fun _ p e => (p.unpaid w.2.1).2 (e.symm ▸ a))
    rw [l,margin,if_pos a,Scalar.F0]
    linarith only [b.tangent,extra_le w u,A.reserved_full u]
  have r : ¬Backed A.H t u := by
    rintro ⟨d,_,e,_,v,_⟩
    exact a ⟨d,e,v⟩
  rw [margin,if_neg a,reserved_none r,no_extra a,add_zero,add_zero,add_zero]
  have c : A.firstAmount = Scalar.F0 A.n / 2 := by simp [firstAmount,h.arity,Scalar.F0]
  have n : 0 ≤ Scalar.F0 A.n / 2 := div_nonneg (add_nonneg b.C0_nn b.G0_nn) (by norm_num)
  exact Role.per_le _ _ _ n (fun _ _ q r => q.unique w.2.1 r) (fun _ _ _ => c.le)

namespace Parts
theorem old_pair_cost (s : A.Parts z x) (w : A.Valid) (p : A.tape.Catalog t W)
    (o : (W.window z).emptyOld) (r : x.card = 2) : A.slotCost W ≤ Scalar.F0 A.n := by
  obtain ⟨u,v,h⟩ := of_two (s.ar.trans r)
  have e := s.repeats w.2.1 p h o
  have n : ¬A.tape.covered t z := fun a => (p.covered s.out).mpr a o
  rw [pair_cost w h,crossFee,s.no_cover n,restored_pair h,
    counterFee,h.repeat_charge e,grossAt,gross_repeat h e]
  linarith only [repeat_side (W:=W) w h e,repeat_side (W:=W) w h.flip e.flip,last_margin h]

#print axioms old_pair_cost
end Parts

end
end Aloha.Frame
