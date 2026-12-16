import CausalInput

/-! Identification of the bounded runs with the first public
stopping time on the same input. The history below continues even
after a halt, for the sole purpose of defining a first hitting time. -/
namespace Aloha.Reference
open MeasureTheory Access Poisson Finset
open scoped ENNReal Classical
noncomputable section

variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω]
variable {Y : Type} [MeasurableSpace Y]

namespace Policy
variable (q : Policy X)

def feedback (h : History) (x : ℕ → Multiset X) : ℕ → History
  | 0 => h
  | n+1 =>
    let S := q.query h
    let k := fun i => (takeSet S (x i)).card
    if ∀ i, k i = 0 then feedback (.idle :: h) (fun i => takeSet Sᶜ (x i)) n
    else if ∀ i, k i ≤ 1 then feedback (.success :: h) (fun i => takeSet Sᶜ (x i)) n
    else feedback (.collision :: h) x n

theorem feedback_length (h : History) (x : ℕ → Multiset X) (n : ℕ) :
    (q.feedback h x n).length = h.length + n := by
  induction n generalizing h x with
  | zero => rfl
  | succ n ih =>
    rw [feedback]
    split_ifs <;> rw [ih,List.length_cons] <;> omega

end Policy
namespace Stopped
variable (p : Stopped X)

theorem full_clock (q : Policy X) (n : ℕ) (h : History) (x : ℕ → Multiset X) :
    (((continuous q).cut n h).onUnion x).slots = n := by
  induction n generalizing h x with
  | zero => rfl
  | succ n ih =>
    rw [cut,if_neg (show ¬(continuous q).halt h from id),Script.onUnion]
    split_ifs <;> simp only [Outcome.thenRun,ih,add_comm]

theorem cut_at (n k : ℕ) (h : History) (x : ℕ → Multiset X)
    (go : ∀ j < k, ¬p.halt (p.plan.feedback h x j))
    (halt : k < n → p.halt (p.plan.feedback h x k)) :
    (p.cut n h).onUnion x = ((continuous p.plan).cut (min n k) h).onUnion x := by
  induction n generalizing k h x with
  | zero => rw [Nat.zero_min]; rfl
  | succ n ih =>
    cases k with
    | zero =>
      have t : p.halt h := halt (by omega)
      rw [cut,if_pos t,Nat.min_zero]; rfl
    | succ k =>
      have t : ¬p.halt h := go 0 (Nat.zero_lt_succ _)
      have a (j : ℕ) (v : j < k) := go (j+1) (by omega)
      have b (v : k < n) := halt (by omega)
      simp only [Policy.feedback] at a b
      rw [Nat.succ_min_succ,cut,if_neg t,cut,if_neg (show ¬(continuous p.plan).halt h from id),
        Script.onUnion,Script.onUnion]
      change _ = (if ∀ i, (takeSet (p.plan.query h) (x i)).card = 0 then _
        else if ∀ i, (takeSet (p.plan.query h) (x i)).card ≤ 1 then _ else _)
      split_ifs with d e
      · simp only [d,forall_const,if_true] at a b
        rw [ih k _ _ a b]; rfl
      · simp only [d,e,forall_const,if_false,if_true] at a b
        rw [ih k _ _ a b]; rfl
      · simp only [d,e,if_false] at a b
        rw [ih k _ _ a b]

variable (x : ℕ → Multiset X)

def stops (n : ℕ) := p.halt (p.plan.feedback [] x n)

def first : ℝ≥0∞ :=
  if e : ∃ n, p.stops x n then (Nat.find e : ℕ) else ∞

theorem first_run (e : ∃ n, p.stops x n) (n : ℕ) :
    (p.cut n []).onUnion x = ((continuous p.plan).cut (min n (Nat.find e)) []).onUnion x :=
  p.cut_at n (Nat.find e) [] x (fun _ u => Nat.find_min e u) (fun _ => Nat.find_spec e)

theorem never_run (e : ¬∃ n, p.stops x n) (n : ℕ) :
    (p.cut n []).onUnion x = ((continuous p.plan).cut n []).onUnion x := by
  simpa only [min_self] using p.cut_at n n [] x
    (fun j _ t => e ⟨j,t⟩) (fun a => (lt_irrefl _ a).elim)

theorem clock_eq (n : ℕ) : ENNReal.ofReal (p.timeAt x n) = min (n:ℝ≥0∞) (p.first x) := by
  rw [first,timeAt,ENNReal.ofReal_natCast]
  split
  · rename_i e; rw [first_run p x e,full_clock]
    rcases le_total n (Nat.find e) with v|v
    · rw [min_eq_left v,min_eq_left (Nat.cast_le.mpr v)]
    rw [min_eq_right v,min_eq_right (Nat.cast_le.mpr v)]
  rename_i e; rw [never_run p x e,full_clock,min_eq_left le_top]

theorem duration_eq_first : (⨆ n, ENNReal.ofReal (p.timeAt x n)) = p.first x := by
  simp_rw [clock_eq]
  refine le_antisymm (iSup_le fun n => min_le_right _ _) ?_
  by_contra! h
  obtain ⟨n,u⟩ := ENNReal.exists_nat_gt (ne_of_lt (lt_of_lt_of_le h le_top))
  exact not_lt_of_ge (le_iSup (fun j : ℕ => min (j:ℝ≥0∞) (p.first x)) n) (lt_min u h)

theorem delivered_eq_first (a : Monotone x) (e : ∃ n, p.stops x n) :
    (⨆ n, ENNReal.ofReal (p.winsAt x n)) =
      ENNReal.ofReal ((continuous p.plan).winsAt x (Nat.find e)) := by
  have t (n : ℕ) : p.winsAt x n =
      (continuous p.plan).winsAt x (min n (Nat.find e)) := by
    rw [winsAt,winsAt,p.first_run x e]
  simp_rw [t]
  refine le_antisymm (iSup_le fun n => ENNReal.ofReal_le_ofReal
    (((continuous p.plan).path_mono x a).2 (min_le_right _ _))) ?_
  exact le_iSup_of_le (Nat.find e) (by rw [min_self])

#print axioms duration_eq_first
#print axioms delivered_eq_first
end Stopped
end
end Aloha.Reference
