import RoleOptions

/-! A single choice of the one-group bound at a fixed atom k.
The test for a potential reserve uses only the exterior. If its
price is below the ordinary split price that test is immaterial. -/
namespace Aloha.Tape
open Geometry Finset Poisson Time Price Pricing
open scoped Classical
noncomputable section

variable {K J I : Type} [Fintype K] {D : Tape K} {t : ℕ} {w : K → ℝ}
  {W : Reference.Word K J I} {x z : Multiset K} {d e k l : K} {n : Profile}


def preferReserve (D : Tape K) (t : ℕ) (z : Multiset K) (k d : K) (b : ℝ) (n : Profile) :=
  D.outsidePair t z k d ∧ n.d1 < Scalar.Pi b

def oneFee (D : Tape K) (t : ℕ) (z : Multiset K) (k d : K) (a b : ℝ) (n : Profile) :=
  if D.pending t d then
    if D.preferReserve t z k d b n then n.gs else n.gs + hit0 a n b
  else Shape.survivorRate b

def mixedFee (D : Tape K) (t : ℕ) (z : Multiset K) (k d : K) (b : ℝ) (n : Profile) :=
  if D.pending t d then
    if D.preferReserve t z k d b n then Scalar.Pi b else n.d1
  else solo

omit [Fintype K] in
theorem fee_nn (D : Tape K) (t : ℕ) (z : Multiset K) (k d : K) (b : ℝ) (v : Basic n) :
    0 ≤ D.mixedFee t z k d b n := by
  unfold mixedFee
  split_ifs
  · exact Frame.pi_nonneg _
  · exact v.d1_nn
  exact by norm_num [solo]

omit [Fintype K] in
theorem d1_fee (u : D.pending t d) (z : Multiset K) (k : K) (b : ℝ) (n : Profile) :
    n.d1 ≤ D.mixedFee t z k d b n := by
  rw [mixedFee,if_pos u]
  split
  · next h => exact h.2.le
  exact le_rfl

omit [Fintype K] in
theorem pi_fee (u : D.outsidePair t z k d) {b : ℝ} (bn : 0 ≤ b) (n : Profile) :
    Scalar.Pi b ≤ D.mixedFee t z k d b n := by
  unfold mixedFee preferReserve
  split_ifs with a e
  · exact le_rfl
  · exact le_of_not_gt fun t => e ⟨u,t⟩
  exact (Frame.pi_cap bn).trans (by norm_num [lamR,mu,L,solo])

end
end Aloha.Tape

namespace Aloha.Frame
open Geometry Finset Poisson Time Price Pricing Graph
open scoped Classical
noncomputable section

variable {P K : Type} [Fintype K] [Fintype P] {t : ℕ} {A : Frame P K t}
  {q r : Role P t} {i j : ℕ} {u v y d e : P} {z x : Multiset K}

variable {J I : Type} {W : Reference.Word K J I}


abbrev span (A : Frame P K t) (W : Reference.Word K J I) (z : Multiset K) :=
  len (part A.w A.B) (W.window z).E

omit [Fintype P] in
theorem span_nn (A : Frame P K t) (W : Reference.Word K J I) (z : Multiset K) :
    0 ≤ A.span W z := len_nn (part_nn A.wn _) _

theorem span_le (w : A.Valid) (W : Reference.Word K J I) (z : Multiset K) :
    A.span W z ≤ A.a := by
  rw [span,len_part,← length_at w]
  exact len_le A.wn inter_subset_right

namespace Parts
variable (s : A.Parts z x) (w : A.Valid) (p : A.tape.Catalog t W)
  (c : A.tape.covered t z) {k : K} (g : A.tape.groups t z = {k}) (h : Single A.H t u)
include s w p c g h

theorem single_one : A.slotCost W ≤ A.tape.oneFee t z (A.loc u) k A.a (A.span W z) A.n := by
  have n : ¬Multiple A.H t u := by rw [s.singleton_multiple w.2.1 h,g,card_singleton]; decide
  have f : ¬Fresh A.H t u := by
    obtain ⟨_,_,_,y⟩ := s.single_group w.2.1 h (show k ∈ _ by simp [g])
    exact fun r => r.earlier y
  rw [single_cost w h,one_charge h n,add_zero,Tape.oneFee]
  by_cases d : A.tape.pending t k
  · rw [if_pos d]
    have zf : A.aloneBill W u = 0 := by
      refine Role.per_off _ _ _ ?_
      intro q a _
      have e := a.group w s
      rw [g,mem_singleton] at e
      exact a.not_pending (e.symm ▸ d)
    rw [bill_single w h,zf,add_zero,add_comm]
    have y := fixed_special w h f
    by_cases v : A.tape.preferReserve t z (A.loc u) k (A.span W z) A.n
    · have off : A.hitBill u = 0 := by
        refine Role.per_off _ _ _ ?_
        rintro q a rfl
        have e := a.origin_group w s
        rw [g,mem_singleton] at e
        exact a.clear_single w s h (by rw [e]; exact v.1)
      rw [if_pos v,off,add_zero]
      exact y
    rw [if_neg v]
    refine add_le_add y (Role.per_le _ _ _ (hit0_nn _ _ _)
      (fun _ _ a b => a.unique w.2.1 b) ?_)
    rintro q a rfl
    rw [span,len_part]
    exact a.single_price w h (s.shared_E w.2.1 c p h.hit)
  have old (d' : P) (o : Earlier A.H t u d') : Delivered A.H t d' := by
    have e := s.old_group w.2.1 h o
    rw [g,mem_singleton] at e
    exact by_contra fun a => d (e ▸ w.2.1.pending_iff.mpr a)
  have noHit : A.hitBill u = 0 := by
    refine Role.per_off _ _ _ ?_
    rintro q a rfl
    exact a.pending w (old _ a.root.earlier)
  rw [if_neg d,fixed_special_off w h f (.inr old),add_zero,bill_single w h,noHit,zero_add]
  exact Role.per_le _ _ _ (Shape.rate_range (A.span_nn W z)).1
    (fun _ _ a b => a.unique w.2.1 b) (fun _ _ _ => (s.single_width h W).le)

#print axioms single_one
end Parts

end
end Aloha.Frame
