import Withdrawals

/-! Exact payments at a pair. The last deposit is split back out of
the net payment for the one-point deletion integral. -/
namespace Aloha.Time
open Finset Price
open scoped Classical
noncomputable section

variable {P : Type} {H : History P} {i j k t T : ℕ} {a b d v x y : P}
  {A : ℕ → ℝ}

def lastPart (H : History P) (A : ℕ → ℝ) (k t : ℕ) :=
  if ∃ d, thirdD H k t d ∧ Fresh H t d ∧ ¬Delivered H t d then
    max (rho - initial (A k)) 0 else 0

def deposit (H : History P) (A : ℕ → ℝ) (t : ℕ) :=
  ∑ k ∈ closings H t, lastPart H A k t

def gross (H : History P) (A : ℕ → ℝ) (t : ℕ) :=
  withdrawal H A t + deposit H A t

theorem lastPart_nonneg (H : History P) (A : ℕ → ℝ) (k t : ℕ) :
    0 ≤ lastPart H A k t := by
  unfold lastPart
  split
  · exact le_max_right _ _
  exact le_rfl

theorem deposit_nonneg (H : History P) (A : ℕ → ℝ) (t : ℕ) :
    0 ≤ deposit H A t := sum_nonneg (fun _ _ => lastPart_nonneg _ _ _ _)

theorem no_deposit (n : ¬DD H t) (A : ℕ → ℝ) : deposit H A t = 0 := by
  apply sum_eq_zero
  intro i _
  apply if_neg
  rintro ⟨_,⟨_,_,p⟩,_⟩
  exact n p.dd

theorem DClose.withdrawal (h : DClose H k t x v d) (A : ℕ → ℝ) :
    Time.withdrawal H A t = dNet H A k t d := by
  rw [Time.withdrawal,sum_eq_single_of_mem k (mem_closings.mpr h.cl),h.payout]
  exact fun _ _ n => h.dd.unmarked (fun m => n (h.dd.unique m h.mark)) A

theorem DClose.deposit (h : DClose H k t x v d) (A : ℕ → ℝ) :
    Time.deposit H A t = if Fresh H t d ∧ ¬Delivered H t d then
      max (rho - initial (A k)) 0 else 0 := by
  rw [Time.deposit,sum_eq_single_of_mem k (mem_closings.mpr h.cl)]
  · have u : thirdD H k t d := ⟨_,_,h⟩
    have e : (∃ z, thirdD H k t z ∧ Fresh H t z ∧ ¬Delivered H t z) ↔
        Fresh H t d ∧ ¬Delivered H t d := by
      refine ⟨?_,fun f => ⟨d,u,f⟩⟩
      rintro ⟨z,p,f⟩
      exact u.unique p ▸ f
    simp [lastPart,e]
  intro i _ n
  apply if_neg
  rintro ⟨_,⟨_,_,g⟩,_⟩
  exact n (h.dd.unique g.mark h.mark)

theorem DClose.gross (h : DClose H k t x v d) (A : ℕ → ℝ) :
    Time.gross H A t = if Fresh H t d ∧ Delivered H t d then beta - gamma else rho := by
  rw [Time.gross,h.withdrawal,h.deposit,dNet]
  by_cases f : Fresh H t d <;> by_cases q : Delivered H t d <;> simp [f,q]

theorem DD.close_exists (h : DD H t) (c : Closes H k t) :
    ∃ i x v d, DClose H i t x v d := by
  obtain ⟨i,m⟩ := h.existsMark c
  obtain ⟨d,x,v,g⟩ := h.third m
  exact ⟨i,x,v,d,g⟩

theorem Mixed.gross (h : Mixed H t) (q : ¬DD H t) (A : ℕ → ℝ) :
    Time.gross H A t = (closings H t).card * win := by
  have g : Time.withdrawal H A t = ∑ _k ∈ closings H t, win :=
    sum_congr rfl fun _ m => h.payout q (mem_closings.mp m) A
  simp [Time.gross,no_deposit q,g]

theorem Joining.gross (h : Joining H t) (c : Closes H k t) (A : ℕ → ℝ) :
    Time.gross H A t = 2*J := by
  obtain ⟨i,u⟩ := c.first_exists
  rw [Time.gross,no_deposit h.old.2.1,add_zero,withdrawal,
      sum_eq_single_of_mem i (mem_closings.mpr u.1),h.payout u.1,if_pos u]
  intro j m n
  rw [h.payout (mem_closings.mp m),if_neg (fun e => n (e.unique u))]

theorem nothing_closes (n : ¬∃ k, Closes H k t) :
    closings H t = ∅ := by
  ext k
  simp [show ¬Closes H k t from fun g => n ⟨k,g⟩]

theorem gross_empty (n : ¬∃ k, Closes H k t) (A : ℕ → ℝ) : gross H A t = 0 := by
  simp [gross,withdrawal,deposit,nothing_closes n]

theorem gross_no_pair [Fintype P] (n : arity H t ≠ 2) (A : ℕ → ℝ) :
    gross H A t = 0 := by
  apply gross_empty _ A
  rintro ⟨k,c⟩
  obtain ⟨_,_,p⟩ := c.pair
  exact n p.arity

theorem gross_repeat (p : Pair H t a b) (e : Earlier H t a b) (A : ℕ → ℝ) :
    gross H A t = 0 := by
  apply gross_empty _ A
  rintro ⟨k,c⟩
  obtain ⟨i,l,q⟩ := e
  have ⟨x,y⟩ := c.both p
  exact c.first l ⟨_,_,x,y,q⟩

theorem payout_range (H : History P) (A : ℕ → ℝ) (k t : ℕ) :
    0 ≤ payout H A k t ∧ payout H A k t ≤ rho := by
  by_cases c : Closes H k t
  · by_cases q : DD H t
    · by_cases m : Mark H k t
      · obtain ⟨d,x,v,h⟩ := q.third m
        rw [h.payout,dNet]
        have f := (initial_range (A k)).1
        have g : 0 ≤ initial (A k) := betaPos.le.trans f
        split
        · split
          · norm_num [beta,gamma,rho]
          have n : 0 ≤ rho := by norm_num [rho]
          exact ⟨sub_nonneg.mpr (max_le (sub_le_self _ g) n),sub_le_self _ (le_max_right _ _)⟩
        norm_num [rho]
      rw [q.unmarked m]
      norm_num [rho]
    rw [payout,if_pos c]
    simp only [q,↓reduceIte]
    split_ifs <;> norm_num [beta',beta,win,phi,rho,J,xi,delta]
  rw [payout_none c]
  norm_num [rho]

theorem withdrawal_nonneg (H : History P) (A : ℕ → ℝ) (t : ℕ) : 0 ≤ withdrawal H A t :=
  sum_nonneg (fun i _ => (payout_range H A i t).1)

theorem gross_nonneg (H : History P) (A : ℕ → ℝ) (t : ℕ) : 0 ≤ gross H A t :=
  add_nonneg (withdrawal_nonneg H A t) (deposit_nonneg H A t)

#print axioms DClose.gross
#print axioms Mixed.gross
#print axioms Joining.gross
end
end Aloha.Time
