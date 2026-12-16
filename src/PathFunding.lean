import FirstMarks

/-! No withdrawal can be counted at two slots. Sum the actual adjustments
in time order and apply the pathwise graph and reserve inequality. -/
namespace Aloha.Time
open Finset Price
open scoped Classical
noncomputable section

variable {P : Type} {H : History P} {i j k t T : ℕ} {A : ℕ → ℝ} {C : Scene P}

def redeemed (H : History P) (A : ℕ → ℝ) (T k : ℕ) :=
  ∑ t ∈ range T, payout H A k t

theorem Closes.redeemed (c : Closes H k t) (l : t < T) (A : ℕ → ℝ) :
    Time.redeemed H A T k = payout H A k t := by
  rw [Time.redeemed,sum_eq_single_of_mem t (mem_range.mpr l)]
  exact fun _ _ n => payout_none (fun e => n (e.unique c)) A

theorem actual_entry (H : History P) (A : ℕ → ℝ) (T k : ℕ) :
    Entry H A T k (redeemed H A T k) := by
  by_cases e : ∃ t, t < T ∧ Closes H k t
  · obtain ⟨t,l,c⟩ := e
    rw [c.redeemed l]
    exact payout_entry A k l
  have n : redeemed H A T k = 0 := sum_eq_zero
    (fun t m => payout_none (fun c => e ⟨t,mem_range.mp m,c⟩) A)
  rw [n]
  exact .none

theorem Closes.slot (c : Closes H k t) (l : t < T) : k ∈ slots H T :=
  mem_filter.mpr ⟨mem_range.mpr (c.lt.trans l),c.tr⟩

theorem redeemed_sum (H : History P) (A : ℕ → ℝ) (T : ℕ) :
    ∑ k ∈ slots H T, redeemed H A T k = ∑ t ∈ range T, withdrawal H A t := by
  unfold redeemed withdrawal
  rw [sum_comm]
  apply sum_congr rfl
  intro t m
  refine (sum_subset (fun k g => (mem_closings.mp g).slot (mem_range.mp m)) ?_).symm
  exact fun _ _ n => payout_none (fun e => n (mem_closings.mpr e)) A

def provision (H : History P) (A : ℕ → ℝ) (k : ℕ) :=
  if WasTriple H k then allocation H A k else 0

def depositCost [Fintype P] (H : History P) (A : ℕ → ℝ) (t : ℕ) :=
  (∑ v, increase H A t v) + deposit H A t

def adjustment [Fintype P] (H : History P) (A : ℕ → ℝ) (t : ℕ) :=
  provision H A t + depositCost H A t - gross H A t

theorem provision_sum (H : History P) (A : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ range T, provision H A t = ∑ k ∈ slots H T, allocation H A k := by
  simp only [provision,slots,sum_filter]

theorem actual_funding [Fintype P] (leg : Legal C.now) (S : Finset (Ticket P))
    (inc : ∀ q ∈ S, Incidence C q) (lim : ∀ q ∈ S, q.s < T) (A : ℕ → ℝ) :
    (∑ q ∈ S, amount (price C q)) +
      (∑ k ∈ slots C.now T, specialFee C.now k) +
      (∑ k ∈ slots C.now T, soloFee C.now k) ≤
    ∑ t ∈ range T, adjustment C.now A t := by
  have g := exchangeFunding leg S (redeemed C.now A T) inc lim
    (fun k _ => actual_entry C.now A T k)
  simp only [sum_add_distrib,redeemed_sum] at g
  simp only [adjustment,depositCost,gross,sum_add_distrib,sum_sub_distrib,provision_sum]
  linarith only [g]

#print axioms actual_entry
#print axioms redeemed_sum
#print axioms actual_funding
end
end Aloha.Time
