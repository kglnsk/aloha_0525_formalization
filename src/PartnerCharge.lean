import Matching

/-! Changes to the partner counter, with the matching correction. -/
namespace Aloha.Time
open Finset Price
open scoped Classical
noncomputable section

variable {P : Type} {H : History P} {i t T : ℕ} {a b : P}

def token (H : History P) (t : ℕ) (a : P) :=
  if NewPartner H t a then eta else if Single H t a ∧ Multiple H t a then -eta else 0

def saved (H : History P) (t : ℕ) (a : P) :=
  if Multiple H t a ∧ ¬Delivered H t a then eta else 0

theorem token_eq (l : Legal H) (t : ℕ) (a : P) :
    token H t a = saved H (t+1) a - saved H t a := by
  unfold token saved
  rw [delivered_step]
  by_cases n : NewPartner H t a
  · obtain ⟨b,p⟩ := n.pair
    have ns : ¬Single H t a := fun s => s.noPair p
    simp [n,n.1,n.2,ns,l.remaining p.left]
  have e : Multiple H (t+1) a ↔ Multiple H t a :=
    ⟨fun h => by_contra (fun m => n ⟨m,h⟩), fun h => h.mono (by omega)⟩
  by_cases s : Single H t a
  · simp [n,s,e,l.remaining s.hit]
    split <;> simp
  simp [n,s,e]

theorem token_zero (h : ¬H t a) : token H t a = 0 := by
  have n : ¬NewPartner H t a := fun p => by
    obtain ⟨_,q⟩ := p.pair
    exact h q.left
  simp [token,n,show ¬Single H t a from fun s => h s.hit]

variable [Fintype P]
def counter (H : History P) (t : ℕ) := ∑ a, saved H t a
def partnerCharge (H : History P) (t : ℕ) :=
  (∑ a, token H t a) - (if MatchAt H t then psi else 0) + if PaidAt H t then psi else 0

theorem partner_balance (l : Legal H) (t : ℕ) :
    partnerCharge H t = (counter H (t+1) - matchDebt H (t+1)) -
      (counter H t - matchDebt H t) := by
  simp_rw [partnerCharge,token_eq l, sum_sub_distrib]
  unfold counter
  linarith only [matchDebt_step l t]

theorem partner_sum (l : Legal H) (T : ℕ) :
    ∑ t ∈ range T, partnerCharge H t = counter H T - matchDebt H T := by
  induction T with
  | zero =>
    have n : ∀ a, ¬Multiple H 0 a := by simp [Multiple,Earlier]
    simp [matchDebt,counter,saved,n]
  | succ t ih => rw [sum_range_succ,ih,partner_balance l]; ring

theorem partner_closed (l : Legal H) (h : ∀ a, Delivered H T a) :
    ∑ t ∈ range T, partnerCharge H t = 0 := by
  rw [partner_sum l,matchDebt_closed h]
  simp [counter,saved,h]

theorem partner_residual (l : Legal H) (T : ℕ) :
    -(psi*T) ≤ ∑ t ∈ range T, partnerCharge H t := by
  rw [partner_sum l]
  have n : 0 ≤ counter H T :=
    sum_nonneg (fun _ _ => by unfold saved; split <;> norm_num [eta])
  linarith only [n,(matchDebt_range H T).2]

theorem outside_charge (s : arity H t ≠ 1) (p : arity H t ≠ 2) :
    partnerCharge H t = 0 := by
  have na : ¬MatchAt H t := by rintro ⟨_,_,e⟩; exact p e.1.arity
  have nb : ¬PaidAt H t := by rintro ⟨_,_,_,_,_,f,_⟩; exact s f.arity
  have z : ∀ a, token H t a = 0 := by
    intro a
    have q : ¬NewPartner H t a := by
      intro r
      obtain ⟨_,g⟩ := r.pair
      exact p g.arity
    simp [token,q,show ¬Single H t a from fun g => s g.arity]
  simp [partnerCharge,z,na,nb]

theorem Single.charge (s : Single H t a) :
    partnerCharge H t =
      (if Multiple H t a then -eta else 0) + if PaidAt H t then psi else 0 := by
  have na : ¬MatchAt H t := by rintro ⟨_,_,e⟩; exact s.noPair e.1
  have n : ¬NewPartner H t a := by
    intro r
    obtain ⟨_,g⟩ := r.pair
    exact s.noPair g
  rw [partnerCharge,sum_eq_single_of_mem a (mem_univ _)]
  · simp [token,s,n,na]
  exact fun b _ d => token_zero (fun q => d ((s b).mp q))

theorem Pair.charge (p : Pair H t a b) :
    partnerCharge H t = (if NewPartner H t a then eta else 0) +
      (if NewPartner H t b then eta else 0) -
        if NewPartner H t a ∧ NewPartner H t b then psi else 0 := by
  have nb : ¬PaidAt H t := by rintro ⟨_,_,_,_,_,f,_⟩; exact f.noPair p
  have z : ∀ a, ¬Single H t a := fun _ f => f.noPair p
  have eq : ∑ x, token H t x = ∑ x ∈ ({a,b} : Finset P), token H t x := by
    refine (sum_subset (subset_univ _) ?_).symm
    intro x _ h
    exact token_zero (fun q => h (by simpa using (p.mem x).mp q))
  rw [partnerCharge,eq]
  simp [p.ne,token,z,p.match_iff,nb]

theorem Pair.free_charge (p : Pair H t a b) (f : Fresh H t a) (g : Fresh H t b) :
    partnerCharge H t = 0 := by
  simp [p.charge,p.second,p.flip.second,f,g]

theorem Pair.repeat_charge (p : Pair H t a b) (e : Earlier H t a b) :
    partnerCharge H t = 0 := by
  simp [p.charge,p.second,p.flip.second,e,e.flip]

theorem Pair.mixed_charge (p : Pair H t a b) (f : Fresh H t b) (g : ¬Fresh H t a) :
    partnerCharge H t = if Multiple H t a then 0 else eta := by
  have n : ¬Earlier H t a b := fun e => f.earlier e.flip
  simp [p.charge,p.second,p.flip.second,f,g,n]

theorem charge_range (H : History P) (t : ℕ) :
    -eta ≤ partnerCharge H t ∧ partnerCharge H t ≤ 2*eta-psi := by
  by_cases s : arity H t = 1
  · obtain ⟨a,p⟩ := of_one s
    rw [p.charge]
    by_cases h : PaidAt H t
    · norm_num [h,(h.partners p).1,eta,psi]
    rw [if_neg h]
    split <;> norm_num [eta,psi]
  by_cases q : arity H t = 2
  · obtain ⟨a,b,p⟩ := of_two q
    by_cases h : NewPartner H t a <;> by_cases k : NewPartner H t b <;>
      norm_num [p.charge,h,k,eta,psi]
  norm_num [outside_charge s q,eta,psi]

#print axioms partner_sum
#print axioms partner_closed
#print axioms partner_residual
#print axioms Single.charge
#print axioms Pair.charge
end
end Aloha.Time
