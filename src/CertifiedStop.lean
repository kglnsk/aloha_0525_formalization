import UnionBound

/-! A public stopping rule for complete certification of a target.
It allows queries outside the target and ignores all additional
deliveries when deriving the required lower bound. -/
namespace Aloha.Reference
open MeasureTheory Access Poisson Finset
open scoped ENNReal Classical
noncomputable section

variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω]
variable {Y : Type} [MeasurableSpace Y]

namespace Policy
variable (q : Policy X) (μ : Measure X)

def uncovered : History → Set X
  | [] => Set.univ
  | .idle :: h | .success :: h => uncovered h ∩ (q.query h)ᶜ
  | .collision :: h => uncovered h

theorem uncovered_meas (h : History) : MeasurableSet (q.uncovered h) := by
  induction h with
  | nil => exact MeasurableSet.univ
  | cons r h ih =>
    cases r <;> first | exact ih.inter (q.measurable h).compl | exact ih

/-- Only the measure of the unexamined part of the target matters.
Testing for a null set is a decision based solely on the public word. -/
def certify : Stopped X := ⟨q,fun h => μ (q.uncovered h) = 0⟩

theorem early (n : ℕ) (h : History) (z : Multiset X)
    (t : (((q.certify μ).cut n h).run z).slots < n) :
    ∃ j, μ (q.uncovered j) = 0 ∧
      q.uncovered h ∩ (((q.certify μ).cut n h).run z).keep = q.uncovered j := by
  induction n generalizing h z with
  | zero => omega
  | succ n ih =>
    rw [Stopped.cut] at t ⊢
    by_cases ph : (q.certify μ).halt h
    · rw [if_pos ph]; exact ⟨h,ph,by simp [Script.run]⟩
    rw [if_neg ph] at t ⊢
    simp only [Script.run] at t ⊢
    split_ifs at t ⊢ <;> simp only [Outcome.thenRun] at t ⊢
    · rw [← Set.inter_assoc]
      exact ih (.idle :: h) _ (by omega)
    · rw [← Set.inter_assoc]
      exact ih (.success :: h) _ (by omega)
    · rw [Set.univ_inter]
      exact ih (.collision :: h) _ (by omega)

theorem covered (n : ℕ) {z y : Multiset X} (sub : y ≤ z)
    (no : ∀ h, μ (q.uncovered h) = 0 → takeSet (q.uncovered h) y = 0)
    (t : (((q.certify μ).cut n []).run z).slots < n) :
    y.card ≤ (((q.certify μ).cut n []).run z).wins := by
  let s := (q.certify μ).cut n []
  obtain ⟨j,h,e⟩ := q.early μ n [] z t
  rw [uncovered,Set.univ_inter] at e
  have a : takeSet (s.run z).keep y = 0 := e.symm ▸ no j h
  have b := take_cards (s.run z).keep y
  rw [a,Multiset.card_zero] at b
  have c := take_cards (s.run z).keep z
  have d := (s.bounds z).2.2
  unfold Script.rest at d
  have w := Multiset.card_le_card (take_mono (s.run z).keepᶜ sub)
  change y.card ≤ (s.run z).wins
  omega

end Policy

namespace JointQueries
variable {q : Ω → Policy X} (m : JointQueries q)
include m

theorem uncovered (h : History) :
    MeasurableSet {z : Ω × X | z.2 ∈ (q z.1).uncovered h} := by
  induction h with
  | nil => exact MeasurableSet.univ
  | cons r h ih =>
    cases r <;> first | exact ih.inter (m h).compl | exact ih

theorem certify (μ : Measure X) [IsFiniteMeasure μ] :
    Stopped.Joint (fun ω => (q ω).certify μ) := by
  refine ⟨m,fun h => ?_⟩
  exact measurableSet_eq_fun
    (measurable_measure_prodMk_left (ν:=μ) (m.uncovered h)) measurable_const

end JointQueries

theorem PoissonSample.avoids {μ : Measure X} {π : Measure Y} [IsProbabilityMeasure π]
    {x : Y → Multiset X} (l : PoissonSample μ π x) (q : Policy X) :
    ∀ᵐ y ∂π, ∀ h, μ (q.uncovered h) = 0 → takeSet (q.uncovered h) (x y) = 0 := by
  let _ : Fintype Reply := Fintype.ofList [.idle,.success,.collision]
    (by intro r; cases r <;> simp)
  apply ae_all_iff.mpr
  intro h
  by_cases a : μ (q.uncovered h) = 0
  · exact (l.null_empty (q.uncovered_meas h) a).mono fun _ e _ => e
  exact Filter.Eventually.of_forall fun _ p => (a p).elim

#print axioms Policy.covered
end
end Aloha.Reference
