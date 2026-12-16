import PublicClock

/-! The observed public word is measurable and can only depend on
answers to questions before its own horizon. -/
namespace Aloha.Reference
open MeasureTheory Access Poisson Finset
open scoped ENNReal Classical
noncomputable section

variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω]
variable {Y : Type} [MeasurableSpace Y]


namespace Policy
variable (q : Policy X)

theorem feedback_meas {x : Y → Multiset X} (m : Observable x)
    (k : ℕ) (j h : History) :
    MeasurableSet {y | q.feedback j (fun _ => x y) k = h} := by
  let : MeasurableSpace History := ⊤
  suffices Measurable (fun y => q.feedback j (fun _ => x y) k) from
    this (t := {h}) trivial
  induction k generalizing j x with
  | zero => exact measurable_const
  | succ k ih =>
    have d := m _ (q.measurable j)
    have a := m.restrict (q.measurable j).compl
    simp only [feedback,forall_const]
    apply Measurable.ite (measurableSet_eq_fun d measurable_const)
    · exact ih a (.idle::j)
    exact Measurable.ite (measurableSet_le d measurable_const)
      (ih a (.success::j)) (ih m (.collision::j))

theorem feedback_dep (r : Policy X) {n : ℕ} (x y : Fin n → X) (k : ℕ) (j : History) (A : Finset (Fin n))
    (e : ∀ h : History, h.length < j.length+k → ∀ i, x i ∈ q.query h ↔ y i ∈ r.query h) :
    q.feedback j (fun _ => cloud A x) k = r.feedback j (fun _ => cloud A y) k := by
  induction k generalizing j A with
  | zero => rfl
  | succ k ih =>
    have a := e j (by omega)
    have b : {i ∈ A | x i ∈ q.query j} = {i ∈ A | y i ∈ r.query j} := by ext; simp [a]
    have d (r : Reply) (s : Finset (Fin n)) := ih (r::j) s
      (fun h l => e h (by rw [List.length_cons] at l; omega))
    simp only [feedback,takeSet,cloud_filter,cloud_card,b,forall_const]
    split_ifs
    · refine Eq.trans (d .idle _) ?_
      congr 1; funext; apply congrArg (fun s => cloud s y); ext; simp [a]
    · refine Eq.trans (d .success _) ?_
      congr 1; funext; apply congrArg (fun s => cloud s y); ext; simp [a]
    · exact d _ _

theorem uncovered_dep (r : Policy X) (x y : X) (h : History)
    (e : ∀ j : History, j.length < h.length → (x ∈ q.query j ↔ y ∈ r.query j)) :
    x ∈ q.uncovered h ↔ y ∈ r.uncovered h := by
  induction h with
  | nil => simp [uncovered]
  | cons r h ih =>
    have a := ih (fun j t => e j (Nat.lt_succ_of_lt t))
    have b := e h (Nat.lt_succ_self _)
    cases r <;> simp [uncovered,a,b]

#print axioms feedback_dep
end Policy
end
end Aloha.Reference
