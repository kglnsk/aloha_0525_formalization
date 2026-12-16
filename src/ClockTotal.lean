import ClockRace
import Forced

/-! Sum the actual cost over all candidate cells and collisions.
q j i is a length in the success cell j, not a probability.
The collision chosen for such an alternative is i. -/
namespace Aloha.Clock
open Real Normal Finset
open scoped Classical
noncomputable section

variable {J I : Type} [Fintype I] [Fintype J]

structure Plan (J I : Type) [Fintype I] [Fintype J] where
  a : J → ℝ
  b : J → ℝ
  d : I → ℝ
  q : J → I → ℝ
  race : J → I → Race J
  pos : ∀ j, 0 < a j
  bn : ∀ j, 0 ≤ b j
  qn : ∀ j i, 0 ≤ q j i
  partition : ∀ j, ∑ i, q j i = a j-b j
  atMostTwo : ∀ i, (univ.filter fun j => q j i ≠ 0).card ≤ 2
  narrow : ∀ j i, q j i ≠ 0 → (race j i).width ≤ d i-b j

variable (P : Plan J I)
def Plan.mass (j : J) (i : I) := P.q j i * duration (P.d i + (P.a j-P.b j)) (clock (P.a j))
def Plan.cost (j : J) (i : I) := P.q j i * loss (P.a j) (P.a j-P.b j) (P.d i)
def Plan.reward := ∑ j, gain (P.a j) (P.a j-P.b j)
def Plan.bill := ∑ i, payment (P.d i)
def Plan.saved := ∑ j, ∑ i, P.mass j i

theorem Plan.each (j : J) (i : I) : P.cost j i ≤ payment (P.d i)/2 := by
  have r : P.q j i ≤ P.a j-P.b j := by
    rw [← P.partition j]
    exact single_le_sum (f:=P.q j) (fun k _ => P.qn j k) (mem_univ i)
  exact debit (P.qn j i) r (sub_le_self _ (P.bn j)) _

theorem Plan.pay (i : I) : ∑ j, P.cost j i ≤ payment (P.d i) := by
  let S := univ.filter (fun j => P.q j i ≠ 0)
  rw [← sum_subset (show S ⊆ univ from subset_univ _) (fun j _ h => by
    have e : P.q j i = 0 := by simpa [S] using h
    rw [cost,e,zero_mul])]
  have h := sum_le_card_nsmul S (fun j => P.cost j i) (payment (P.d i)/2) (fun j _ => P.each j i)
  rw [nsmul_eq_mul] at h
  have z : (S.card:ℝ) ≤ 2 := by exact_mod_cast P.atMostTwo i
  linarith only [h,mul_le_mul_of_nonneg_right z (cost_nn (P.d i))]

theorem Plan.get (j : J) :
    gain (P.a j) (P.a j-P.b j) ≤ log 2*(∑ i, P.mass j i) + ∑ i, P.cost j i := by
  let c := P.a j-P.b j
  let T := clock (P.a j)
  have n : 0 ≤ c := (sum_nonneg (fun i _ => P.qn j i)).trans_eq (P.partition j)
  have p := mul_le_mul_of_nonneg_right bits_range.1.le
    (mul_nonneg n (dur_nn (L+c) (clock_nn (P.a j))))
  apply le_trans (b:=c*log 2*duration (L+c) T)
  · change (693/1000)*c*duration (L+c) T ≤ _
    unfold T
    linarith only [p]
  conv_lhs => lhs; lhs; rw [show c = ∑ i, P.q j i from (P.partition j).symm]
  rw [sum_mul,sum_mul,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun i _ => by
    by_cases e : P.q j i = 0
    · simp [cost,mass,e]
    unfold mass cost c T loss
    apply le_of_eq; ring

theorem Plan.total : P.reward-P.bill ≤ log 2*P.saved := by
  have g := sum_le_sum (s:=univ) (fun j _ => P.get j)
  have q := sum_le_sum (s:=univ) (fun i _ => P.pay i)
  rw [sum_add_distrib,← mul_sum] at g
  rw [sum_comm] at q
  unfold reward bill saved
  linarith only [g,q]

#print axioms Plan.total
end
end Aloha.Clock
