import ReserveApply

/-! Split the actual payment into contributions indexed by the one
deleted occurrence. The reserve is a running supremum. Its increment
is bounded by any nonnegative upper bound on the new offers alone. -/
namespace Aloha.Time
open Finset Poisson Price
open scoped Classical
noncomputable section

variable {P Q : Type} {v : P} {x y d r : Q}
  {H : History P} {G : History Q} {t i k : ℕ}

variable {a b d' : P} {L : ℕ → ℝ} {c : ℝ}

def Depositor (H : History P) (t : ℕ) (v : P) :=
  Fresh H t v ∧ ¬Delivered H t v ∧ ∃ k x y, DClose H k t x y v

theorem Depositor.unique (h : Depositor H t a) (q : Depositor H t b) : a = b := by
  obtain ⟨_,_,i,x,y,p⟩ := h
  obtain ⟨_,_,j,z,w,r⟩ := q
  obtain rfl := p.dd.unique p.mark r.mark
  exact thirdD.unique ⟨x,y,p⟩ ⟨z,w,r⟩

theorem deposit_active (h : deposit H L t ≠ 0) : ∃ v, Depositor H t v := by
  by_contra n
  apply h
  apply sum_eq_zero
  intro i _
  apply if_neg
  rintro ⟨v,⟨a,b,c⟩,f,q⟩
  exact n ⟨v,f,q,i,a,b,c⟩

def supplement (H : History P) (L : ℕ → ℝ) (t : ℕ) (v : P) :=
  if Depositor H t v then deposit H L t else 0

theorem supplement_le (n : 0 ≤ c)
    (u : ∀ i a b, DClose H i t a b v → Fresh H t v → ¬Delivered H t v →
      max (rho - initial (L i)) 0 ≤ c) :
    supplement H L t v ≤ c := by
  unfold supplement
  split
  · next h =>
      obtain ⟨f,g,i,a,b,p⟩ := h
      rw [p.deposit,if_pos ⟨f,g⟩]
      exact u i a b p f g
  exact n

variable [Fintype P]
def credit (H : History P) (L : ℕ → ℝ) (t : ℕ) (v : P) :=
  increase H L t v + supplement H L t v

theorem deposit_credits (H : History P) (L : ℕ → ℝ) (t : ℕ) :
    depositCost H L t = ∑ v, credit H L t v := by
  rw [depositCost,show (∑ v, credit H L t v) = _ from sum_add_distrib
    (f:=increase H L t) (g:=supplement H L t)]
  congr 1
  by_cases z : deposit H L t = 0
  · simp [supplement,z]
  obtain ⟨v,p⟩ := deposit_active z
  rw [sum_eq_single_of_mem v (mem_univ _),supplement,if_pos p]
  exact fun a _ n => if_neg (fun e => n (Depositor.unique e p))

theorem increase_le (n : 0 ≤ c)
    (u : ∀ i a b d, Offer H i t a b v d → ¬Delivered H t v →
      offerValue H L i t a b v d ≤ c) :
    increase H L t v ≤ c := by
  rw [increase,sub_le_iff_le_add]
  apply csSup_le (show (offers H L (t+1) v).Nonempty from ⟨0,Or.inl rfl⟩)
  rintro r (rfl|⟨i,j,a,b,d,l,p,g,rfl⟩)
  · exact add_nonneg n (reserve_nonneg _ _ _ _)
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with q|rfl
  · exact (p.applied q g L).trans (le_add_of_nonneg_left n)
  exact (u _ _ _ _ p g).trans (le_add_of_nonneg_right (reserve_nonneg _ _ _ _))

theorem credit_nn (H : History P) (L : ℕ → ℝ) (t : ℕ) (v : P) :
    0 ≤ credit H L t v := by
  refine add_nonneg (sub_nonneg.mpr (reserve_mono (Nat.le_succ t))) ?_
  unfold supplement
  split
  · exact deposit_nonneg _ _ _
  exact le_rfl

theorem credit_le (H : History P) (L : ℕ → ℝ) (t : ℕ) (v : P) :
    credit H L t v ≤ mu + nu + rho := by
  refine add_le_add (increase_le (add_nonneg mupos.le nupos.le) (fun _ _ _ _ _ _ => offerBounds.2))
    (supplement_le (by norm_num [rho]) ?_)
  intro i _ _ _ _ _
  exact max_le (sub_le_self _ (betaPos.le.trans (initial_range _).1)) (by norm_num [rho])

theorem credit_trace (h : credit H L t v ≠ 0) :
    Fresh H t v ∧ ¬Delivered H t v ∧ ∃ i, i < t ∧ H i v ∧ arity H i = 3 := by
  by_contra n
  apply h
  apply le_antisymm _ (credit_nn _ _ _ _)
  rw [credit,← zero_add (0:ℝ)]
  apply add_le_add
  · apply increase_le le_rfl
    intro i _ _ _ o q
    exact False.elim (n ⟨o.owner,q,i,o.lt,o.tr.right,o.tr.arity⟩)
  apply supplement_le le_rfl
  intro i _ _ o f q
  exact False.elim (n ⟨f,q,i,o.cl.lt,o.tr.left,o.tr.arity⟩)

#print axioms deposit_credits
#print axioms credit_trace
end
end Aloha.Time
