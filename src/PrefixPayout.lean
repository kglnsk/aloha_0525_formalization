import PrefixClose

/-! The selected third packet and the withdrawal have no dependence
on future queries. -/
namespace Aloha.Time.Through
open Finset Price
open scoped Classical
noncomputable section

variable {P : Type} {H N : History P} {i j k t u : ℕ} {a b c d x y v : P}
  {L R : ℕ → ℝ} (h : Through H N t)
include h

theorem dclose_fwd (p : DClose H k t x v d) : DClose N k t x v d :=
  ⟨(h.cut p.mark.1.lt.le).triple.mp p.tr,h.mark.mp p.mark,h.pair.mp p.pair,
    h.fresh.mp p.free,h.reversible.mp p.rev⟩

theorem dclose : DClose H k t x v d ↔ DClose N k t x v d :=
  ⟨h.dclose_fwd,h.symm.dclose_fwd⟩

theorem third : thirdD H k t d ↔ thirdD N k t d := by simp only [thirdD,h.dclose]

variable (e : ∀ i, i ≤ t → L i = R i)
include e

theorem take (l : k ≤ t) : takeD H L k t = takeD N R k t := by
  have a : (∃ d, thirdD H k t d) ↔ ∃ d, thirdD N k t d := exists_congr fun _ => h.third
  by_cases b : ∃ d, thirdD H k t d
  · have c := a.mp b
    have q := (h.third.mp b.choose_spec).unique c.choose_spec
    rw [takeD,takeD,dif_pos b,dif_pos c,q]
    simp only [dNet,h.fresh,h.delivered,e k l]
  rw [takeD,takeD,dif_neg b,dif_neg (mt a.mpr b)]

theorem payout_eq (l : k ≤ t) : payout H L k t = payout N R k t := by
  simp only [payout,h.closes,h.uu,h.mark,h.dd,h.take e l,h.mixed,h.joining,h.earliest]

theorem withdrawal_eq : withdrawal H L t = withdrawal N R t := by
  have a : closings H t = closings N t := by ext; simp only [mem_closings,h.closes]
  unfold withdrawal
  exact sum_congr a fun _ b => h.payout_eq e (mem_closings.mp b).lt.le

end
end Aloha.Time.Through
