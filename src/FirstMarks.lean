import ClosingAmounts

/-! The two first closing triples at a pair of free members earn β.
Every additional closing earns β − 2J. -/
namespace Aloha.Time
open Finset Price
open scoped Classical
noncomputable section

variable {P : Type} {H : History P} {i j k t T : ℕ}

def markedSet (H : History P) (t : ℕ) :=
  (closings H t).filter fun k => Mark H k t

@[simp] theorem mem_marked : k ∈ markedSet H t ↔ Mark H k t :=
  ⟨fun h => (mem_filter.mp h).2,fun m => mem_filter.mpr ⟨mem_closings.mpr m.1,m⟩⟩

theorem marked_bound (H : History P) (t : ℕ) :
    (markedSet H t).card ≤ 2 := by
  by_contra! h
  obtain ⟨i,u,j,v,k,w,e,f,g⟩ := two_lt_card.mp h
  exact ((mem_marked.mp u).atMostTwo (mem_marked.mp v) (mem_marked.mp w)).elim e
    (fun z => z.elim f g)

theorem UU.marked_count (u : UU H t) :
    (markedSet H t).card = min (closings H t).card 2 := by
  have sub : markedSet H t ⊆ closings H t := filter_subset _ _
  have top := marked_bound H t
  by_cases eq : markedSet H t = closings H t
  · rw [← eq,min_eq_left top]
  have e : ∃ k, Closes H k t ∧ ¬Mark H k t := by
    by_contra z
    apply eq
    exact Subset.antisymm sub fun k p =>
      mem_marked.mpr (by_contra fun m => z ⟨k,mem_closings.mp p,m⟩)
  obtain ⟨c,n⟩ := Nat.find_spec e
  have two : ∃ i j, i < j ∧ j < Nat.find e ∧ Closes H i t ∧ Closes H j t :=
    by_contra (fun bad => n ⟨c,.inl ⟨u,bad⟩⟩)
  obtain ⟨i,j,l,r,p,q⟩ := two
  have m : ∀ a, a < Nat.find e → Closes H a t → a ∈ markedSet H t :=
    fun a g b => mem_marked.mpr (by_contra fun f => Nat.find_min e g ⟨b,f⟩)
  have low := one_lt_card.mpr ⟨i,m i (l.trans r) p,j,m j r q,l.ne⟩
  have := card_le_card sub
  omega

theorem UU.gross (u : UU H t) (A : ℕ → ℝ) :
    Time.gross H A t =
      (min (closings H t).card 2 : ℕ)*beta + ((closings H t).card-2 : ℕ)*beta' := by
  have dif : Time.withdrawal H A t =
      ∑ k ∈ closings H t, (beta' + if Mark H k t then beta - beta' else 0) := by
    apply sum_congr rfl
    intro k m
    rw [u.payout (mem_closings.mp m)]
    split <;> ring
  have e : ((closings H t).card : ℝ) =
      (min (closings H t).card 2 : ℕ) + (((closings H t).card-2 : ℕ) : ℝ) := by
    exact_mod_cast (show (closings H t).card =
      min (closings H t).card 2 + ((closings H t).card-2) by omega)
  rw [Time.gross,no_deposit (fun d => d.notUU u),dif,sum_add_distrib,← sum_filter,
    sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  change ((closings H t).card : ℝ)*beta' + ((markedSet H t).card : ℝ)*(beta-beta')+0 = _
  rw [u.marked_count,e]
  ring

theorem UU.one (u : UU H t) (c : Closes H i t) (A : ℕ → ℝ) :
    beta ≤ Time.gross H A t := by
  have g : 0 < (closings H t).card := card_pos.mpr ⟨i,mem_closings.mpr c⟩
  rw [u.gross]
  have f : 1 ≤ (min (closings H t).card 2 : ℕ) := by omega
  have v := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ (min (closings H t).card 2 : ℕ)
    by exact_mod_cast f) betaPos.le
  have n : 0 ≤ beta' := by norm_num [beta',beta,J,xi,delta]
  linarith only [v,mul_nonneg (Nat.cast_nonneg (α:=ℝ) ((closings H t).card-2)) n]

theorem UU.two (u : UU H t) (c : Closes H i t) (d : Closes H j t) (n : i ≠ j) (A : ℕ → ℝ) :
    2*beta ≤ Time.gross H A t := by
  have g := one_lt_card.mpr ⟨i,mem_closings.mpr c,j,mem_closings.mpr d,n⟩
  rw [u.gross,min_eq_right (by omega : 2 ≤ (closings H t).card),Nat.cast_ofNat]
  have q : 0 ≤ beta' := by norm_num [beta',beta,J,xi,delta]
  exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) q)

#print axioms UU.gross
end
end Aloha.Time
