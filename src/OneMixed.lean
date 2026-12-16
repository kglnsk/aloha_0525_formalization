import OneTariff

/-! The mixed side of the same tariff. An enhanced reserve would
require two distinct exterior labels in one group. Any ordinary
reserve leaves an exterior pair, so the common tariff covers it. -/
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

variable (g : A.tape.groups t z = {k})
include s w c h fr g

theorem no_enhanced : ¬Enhanced A.H t u := by
  intro b
  obtain ⟨d,r,e,n,f,i,m,a⟩ := b.close h fr
  have y := (Tape.mem_missed.mp (s.old_missed w.2.1 c h e)).1
  have q := s.triple_group w.2.1 h m.lt a
  rw [g,mem_singleton] at y q
  exact f (label_unique h.left n e (y.trans q.symm))

include p
theorem one_reserve :
    A.reserved u ≤ A.tape.mixedFee t z (A.loc u) k (A.span W z) A.n := by
  by_cases b : Backed A.H t u
  · have a := s.shared_E w.2.1 c p h.left
    refine le_trans ?_
      (Tape.pi_fee (s.reserve_trace w.2.1 c h b g) (A.span_nn W z) A.n)
    rw [span,len_part]
    exact reserved_pi (s.no_enhanced w c h fr g) a.1 a.2
  rw [reserved_none b]
  exact Tape.fee_nn _ _ _ _ _ _ w.2.2.2.verified.basic

theorem one_pay : A.regularBill W u + A.reserved u ≤
    A.tape.mixedFee t z (A.loc u) k (A.span W z) A.n := by
  rcases split_options w h (s.no_pair w.2.1 c h.left h.right) W with
    ⟨q,a,rfl,y,f⟩|⟨q,a,rfl,y,f⟩|y
  · have e := a.origin_group w s
    rw [g,mem_singleton] at e
    have d := a.one_group w s (by rw [g,card_singleton])
    rw [y,f,add_zero,Separate.plain h d,← e]
    exact Tape.d1_fee a.group_pending _ _ _ _
  · have e := a.group w s
    rw [g,mem_singleton] at e
    rw [y,f,add_zero,← e,Tape.mixedFee,if_neg a.not_pending]
  rw [y,zero_add]
  exact s.one_reserve w p c h fr g

include un
theorem mixed_one : A.slotCost W ≤ A.tape.mixedFee t z (A.loc u) k (A.span W z) A.n + eta := by
  have b : ¬Multiple A.H t u :=
    s.few_unique w.2.1 c h ((card_le_card (A.tape.groups_sub _ _ _)).trans (by rw [g,card_singleton]))
  rw [mixed_identity w h fr un,s.small_cross h (by rw [g,card_singleton]),add_zero,
    restored_mixed h fr,if_neg b]
  exact (sub_le_self _ (gross_nonneg _ _ _)).trans (add_le_add (s.one_pay w p c h fr g) le_rfl)

#print axioms mixed_one
end Parts

end
end Aloha.Frame
