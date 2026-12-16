import PrefixOffer

/-! The last deposit occurs on both sides of the accounting identity.
Cancelling it first isolates the exact terms needed along a single path. -/
namespace Aloha.Time.Through
open Finset Price
open scoped Classical
noncomputable section

variable {P : Type} {H N : History P} {i j k t u : ℕ} {a b c d x y v : P}
  {L R : ℕ → ℝ} (h : Through H N t)
include h

variable [Fintype P]
variable (e : ∀ i, i ≤ t → L i = R i)
include e

theorem adjustment_eq : adjustment H L t = adjustment N R t := by
  have g : (∑ v, increase H L t v) = ∑ v, increase N R t v :=
    sum_congr rfl fun _ _ => h.increase_eq e
  unfold adjustment depositCost gross
  rw [h.provision_eq (e t le_rfl),g,h.withdrawal_eq e]
  ring

theorem funded : fundedCost H L t = fundedCost N R t := by
  rw [fundedCost,fundedCost,h.adjustment_eq e,h.firstCost_eq,h.secondCost_eq]

end
end Aloha.Time.Through

namespace Aloha.Tape
open Geometry Finset Poisson Time Price Pricing
open scoped Classical
noncomputable section

variable {K J I : Type} [Fintype K] {D : Tape K} {t : ℕ} {w : K → ℝ}
  {W : Reference.Word K J I} {x z : Multiset K} {d e k l : K}

variable [Schedule] {wn : 0 ≤ w}
variable {P : Type} [Fintype P]

theorem view_balance (D : Tape K) (t : ℕ) (wn : 0 ≤ w) (loc : P → K) :
    (D.view t wn loc).balance =
    partnerCharge (D.history loc) t + fundedCost (D.history loc) (D.lengths w) t := by
  have g := (D.clip_through t loc).symm
  exact congrArg₂ (· + ·) g.partner
    (g.funded (L := (D.clip t).lengths w) (fun _ l => clip_lengths w l))

#print axioms view_balance

end
end Aloha.Tape
