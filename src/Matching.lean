import Partners
import Rates

/-! Exact accounting for formation and settlement of the matching. -/
namespace Aloha.Time
open Finset Price
open scoped Classical
noncomputable section

variable {P : Type} {H : History P} {i j t u : ℕ} {a b c d : P}

def Unsettled (H : History P) (i t : ℕ) :=
  ∃ a b, Link H i a b ∧ (¬Delivered H t a ∨ ¬Delivered H t b)

def matchDebt (H : History P) (t : ℕ) :=
  ∑ i ∈ range t, if Unsettled H i t then psi else 0

theorem Link.unsettled (h : Link H i a b) :
    Unsettled H i t ↔ ¬Delivered H t a ∨ ¬Delivered H t b := by
  refine ⟨?_,fun p => ⟨a,b,h,p⟩⟩
  rintro ⟨c,d,e,f⟩
  rcases h.1.same e.1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact f
  exact f.symm

theorem Late.open_now (l : Legal H) (h : Late H i t) : Unsettled H i t := by
  obtain ⟨a,b,e,f,_⟩ := h
  exact e.unsettled.mpr (.inl (l.remaining f.hit))

theorem Late.settles (h : Late H i t) : ¬Unsettled H i (t+1) := by
  obtain ⟨a,b,e,f,d⟩ := h
  rw [e.unsettled,delivered_step,delivered_step]
  tauto

theorem unsettled_next :
    Unsettled H i (t+1) ↔ Unsettled H i t ∧ ¬Late H i t := by
  constructor
  · intro h
    refine ⟨?_,fun e => e.settles h⟩
    obtain ⟨a,b,e,f⟩ := h
    rw [delivered_step,delivered_step] at f
    exact e.unsettled.mpr (by tauto)
  rintro ⟨⟨a,b,e,f⟩,n⟩
  rw [e.unsettled,delivered_step,delivered_step]
  have x : Single H t a → ¬Delivered H t b := fun u v => n ⟨a,b,e,u,v⟩
  have y : Single H t b → ¬Delivered H t a := fun u v => n ⟨b,a,e.flip,u,v⟩
  have z : Single H t a → ¬Single H t b := fun u v => e.1.ne (u.unique v)
  tauto

theorem unsettled_initial (l : Legal H) :
    Unsettled H t (t+1) ↔ MatchAt H t := by
  constructor
  · rintro ⟨a,b,e,_⟩
    exact ⟨a,b,e⟩
  rintro ⟨a,b,e⟩
  rw [e.unsettled,delivered_step]
  exact .inl (not_or_intro (l.remaining e.1.left) (fun s => s.noPair e.1))

theorem sum_late (H : History P) (t : ℕ) :
    (∑ i ∈ range t, if Late H i t then psi else 0) = if PaidAt H t then psi else 0 := by
  split
  · next h =>
      obtain ⟨i,m,e⟩ := h
      rw [sum_eq_single_of_mem i (mem_range.mpr m),if_pos e]
      exact fun _ _ n => if_neg (fun g => n (g.only e))
  next h => exact sum_eq_zero (fun i l => if_neg (fun g => h ⟨i,mem_range.mp l,g⟩))

theorem matchDebt_step (l : Legal H) (t : ℕ) :
    matchDebt H t - matchDebt H (t+1) = (if PaidAt H t then psi else 0) -
      (if MatchAt H t then psi else 0) := by
  unfold matchDebt
  rw [sum_range_succ,← sum_late,unsettled_initial l,← sub_sub,← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [unsettled_next]
  by_cases h : Late H i t
  · simp [h,h.open_now l]
  simp [h]

theorem matchDebt_range (H : History P) (t : ℕ) :
    0 ≤ matchDebt H t ∧ matchDebt H t ≤ psi*t := by
  have h : 0 ≤ psi := by norm_num [psi]
  constructor
  · exact sum_nonneg (fun _ _ => by split <;> simp [h])
  calc
    _ ≤ ∑ _i ∈ range t, psi := sum_le_sum (fun _ _ => by split <;> simp [h])
    _ = _ := by simp [mul_comm]

theorem matchDebt_closed (h : ∀ a, Delivered H t a) : matchDebt H t = 0 := by
  apply sum_eq_zero
  intro i _
  apply if_neg
  rintro ⟨a,b,_,g⟩
  exact g.elim (fun f => f (h a)) (fun f => f (h b))

#print axioms matchDebt_step
end
end Aloha.Time
