import Ledger
import Mathlib.Tactic.Choose
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
Sum the local inequalities without charging the same owner or
companion twice. The conclusion is pointwise after the exchange, before
any probabilistic averaging.
-/
namespace Aloha.Time
open Classical Price Finset
noncomputable section
variable {P : Type} [Fintype P]
  {H : History P} {C : Scene P} {A : Nat → ℝ} {T : Nat}

def slots (H : History P) (T : Nat) := (range T).filter (WasTriple H)
def basket (C : Scene P) (S : Finset (Ticket P)) (k : Nat) := S.filter fun q => slot C q = k

/-- A positive deficit uses a distinct owner and at most one other closing
at the same pair. Taking j = k represents no use of a companion. -/
theorem sumDeficits (K : Finset Nat) (debit : Nat → ℝ) (R : P → ℝ)
    (nn : ∀ v, 0 ≤ R v)
    (cover : ∀ k ∈ K, 0 < debit k →
      ∃ v j, j ∈ K ∧ (∃ t x d, DClose H k t x v d ∧ Closes H j t) ∧
        debit k ≤ R v + max (-debit j) 0) :
    ∑ k ∈ K, debit k ≤ ∑ v, R v := by
  let U := K.filter fun k => 0 < debit k
  by_cases ne : U.Nonempty
  · have ex : ∀ k ∈ U, ∃ v j, j ∈ K ∧
        (∃ t x d, DClose H k t x v d ∧ Closes H j t) ∧
        debit k ≤ R v + max (-debit j) 0 := by
      intro k h
      exact cover k (mem_filter.mp h).1 (mem_filter.mp h).2
    obtain ⟨z,hz⟩ := ne
    have : Nonempty P := ⟨Classical.choose (ex z hz)⟩
    choose! own comp good using ex
    have ownInj : Set.InjOn own (↑U : Set Nat) := by
      intro i hi j hj eq
      obtain ⟨_,_,_,a,_⟩ := (good i hi).2.1
      obtain ⟨_,_,_,b,_⟩ := (good j hj).2.1
      rw [eq] at a
      exact (reserveUnique a b).2
    have compInj : Set.InjOn comp (↑U : Set Nat) := by
      intro i hi j hj eq
      obtain ⟨u,_,_,a,ac⟩ := (good i hi).2.1
      obtain ⟨v,_,_,b,bc⟩ := (good j hj).2.1
      rw [eq] at ac
      have l := ac.unique bc
      subst v
      exact a.dd.unique a.mark b.mark
    have sub : U.image comp ⊆ K := by
      intro j hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      exact (good i hi).1
    let gap := fun j => max (-debit j) 0
    have cost : ∑ i ∈ U, debit i ≤ (∑ v, R v) + ∑ j ∈ K, gap j := by
      calc
        _ ≤ ∑ i ∈ U, (R (own i) + gap (comp i)) :=
          sum_le_sum (fun i hi => (good i hi).2.2)
        _ = (∑ v ∈ U.image own, R v) + ∑ j ∈ U.image comp, gap j := by
          rw [sum_add_distrib,sum_image ownInj,sum_image compInj]
        _ ≤ _ := add_le_add
          (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun v _ _ => nn v))
          (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => le_max_right _ _))
    have id : (∑ i ∈ U, debit i) = (∑ k ∈ K, debit k) + ∑ k ∈ K, gap k := by
      rw [← sum_add_distrib]
      unfold U
      rw [sum_filter]
      apply sum_congr rfl
      intro k _
      unfold gap
      split
      · rename_i h
        rw [max_eq_right (by linarith : -debit k ≤ 0),add_zero]
      · rename_i h
        rw [max_eq_left (by linarith : 0 ≤ -debit k)]
        linarith
    linarith
  · have cost : ∑ k ∈ K, debit k ≤ 0 :=
      sum_nonpos fun k hk => le_of_not_gt (fun h => ne ⟨k,mem_filter.mpr ⟨hk,h⟩⟩)
    exact cost.trans (sum_nonneg (fun _ _ => nn _))

theorem ledgerSum (leg : Legal C.now)
    (B : Nat → Finset (Ticket P)) (w : Nat → ℝ)
    (rows : ∀ k ∈ slots C.now T, Rows C k (B k))
    (same : ∀ k ∈ slots C.now T, ∀ q ∈ B k, MatchingSingles C q)
    (en : ∀ k ∈ slots C.now T, Entry C.now A T k (w k)) :
    ∑ k ∈ slots C.now T, debt C A k (B k) (w k) ≤ ∑ v, reserve C.now A T v := by
  apply sumDeficits (H := C.now) _ _ _ (reserve_nonneg C.now A T)
  intro k hk pos
  obtain ⟨t,x,v,d,h,lt,coarse,fine⟩ :=
    deficit (rows k hk) leg (mem_filter.mp hk).2 (same k hk) (en k hk) pos
  by_cases only : ∀ i, Closes C.now i t → i = k
  · exact ⟨v,k,hk,⟨t,x,d,h,h.cl⟩,
      (fine only).trans (le_add_of_nonneg_right (le_max_right _ _))⟩
  · obtain ⟨j,cl,n⟩ : ∃ j, Closes C.now j t ∧ j ≠ k := by
      by_contra h'
      exact only fun j c => Classical.byContradiction fun ne => h' ⟨j,c,ne⟩
    have hj : j ∈ slots C.now T := mem_filter.mpr ⟨mem_range.mpr (lt_trans cl.lt lt),cl.tr⟩
    have slack := companionSlack h leg (rows j hj) (en j hj) cl n
    exact ⟨v,j,hj,⟨t,x,d,h,cl⟩,coarse.trans
      (add_le_add_right ((show nu ≤ -debt C A j (B j) (w j) by linarith).trans
        (le_max_left _ _)) _)⟩

omit [Fintype P] in
theorem amountBill (C : Scene P) (S : Finset (Ticket P)) :
    amount (bill C S) = ∑ q ∈ S, amount (price C q) := by
  unfold amount bill
  rw [Nat.cast_sum,sum_mul]

/-- Deterministic funding theorem for arbitrary finite histories. The
time horizon only needs to include the tickets and withdrawals. -/
theorem funding (leg : Legal C.now) (S : Finset (Ticket P)) (w : Nat → ℝ)
    (good : ∀ q ∈ S, Good C q) (lim : ∀ q ∈ S, q.s < T)
    (pres : ∀ q ∈ S, MatchingSingles C q)
    (en : ∀ k ∈ slots C.now T, Entry C.now A T k (w k)) :
    (∑ q ∈ S, amount (price C q)) +
      (∑ k ∈ slots C.now T, (specialFee C.now k + soloFee C.now k + w k)) ≤
    (∑ k ∈ slots C.now T, allocation C.now A k) +
      (∑ t ∈ range T, ∑ v, increase C.now A t v) := by
  have rows : ∀ k ∈ slots C.now T, Rows C k (basket C S k) := by
    intro k _ q hq
    exact ⟨good q (mem_filter.mp hq).1,(mem_filter.mp hq).2⟩
  have maps : ∀ q ∈ S, slot C q ∈ slots C.now T := by
    intro q hq
    exact mem_filter.mpr ⟨mem_range.mpr (lt_trans (good q hq).finalSafe.1 (lim q hq)),
      through C q,q.x,third C q,(good q hq).finalTriple⟩
  have total : (∑ k ∈ slots C.now T, amount (bill C (basket C S k))) =
      ∑ q ∈ S, amount (price C q) := by
    simp only [amountBill,basket]
    exact sum_fiberwise_of_maps_to maps (fun q => amount (price C q))
  have bal := ledgerSum leg (basket C S) w rows
    (fun _ _ q hq => pres q (mem_filter.mp hq).1) en
  simp only [debt,sum_sub_distrib,sum_add_distrib,total] at bal
  have tel : (∑ t ∈ range T, ∑ v, increase C.now A t v) = ∑ v, reserve C.now A T v := by
    rw [sum_comm]
    exact sum_congr rfl (fun v _ => increases _ _ _ v)
  rw [tel]
  simp only [sum_add_distrib]
  linarith

#print axioms sumDeficits
#print axioms funding
end
end Aloha.Time
