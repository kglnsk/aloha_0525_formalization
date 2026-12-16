import PacketSample

/-! Running a random public policy on an actual configuration.
The joint measurability proof uses only measurability of counts in
fixed sets. It does not impose a measurable packet enumeration. -/
namespace Aloha.Reference
open MeasureTheory Access Poisson Finset
open scoped ENNReal Classical
noncomputable section

variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω]
variable {Y : Type} [MeasurableSpace Y]

variable {Z : Type} [MeasurableSpace Z] {x : Y → Multiset X}

theorem Observable.comp (m : Observable x) {f : Z → Y} (h : Measurable f) :
    Observable (fun z => x (f z)) := fun S s => (m S s).comp h

theorem Observable.select (m : Observable x) {S : Set (Y × X)} (h : MeasurableSet S) :
    Observable (fun y => takeSet (Prod.mk y ⁻¹' S) (x y)) := by
  intro T mt
  simp only [take_take]
  exact (m.joint (h.inter (measurable_snd mt))).comp (measurable_id.prodMk measurable_id)

namespace Stopped
variable {p : Ω → Stopped X}

theorem Joint.comp (m : Joint p) {f : Z → Ω} (h : Measurable f) :
    Joint (fun z => p (f z)) where
  query j := (h.comp measurable_fst |>.prodMk measurable_snd) (m.query j)
  stop j := h (m.stop j)

theorem Joint.run {q : Y → Stopped X} (m : Joint q) (a : Observable x)
    (n : ℕ) (h : History) :
    Measurable (fun y => ((q y).cut n h).time (x y)) ∧
    Measurable (fun y => ((q y).cut n h).delivered (x y)) := by
  induction n generalizing h x with
  | zero =>
    simp only [cut,Script.time,Script.delivered,Script.run]
    exact ⟨measurable_const,measurable_const⟩
  | succ n ih =>
    let z := fun y => takeSet ((q y).plan.query h)ᶜ (x y)
    have v : Observable z := a.select (m.query h).compl
    have d : Measurable (fun y => (takeSet ((q y).plan.query h) (x y)).card) :=
      (a.select (m.query h)).card
    have j (k : ℕ) : MeasurableSet {y | (takeSet ((q y).plan.query h) (x y)).card = k} :=
      measurableSet_eq_fun d measurable_const
    have r := ih v (.idle::h)
    have s := ih v (.success::h)
    have t := ih a (.collision::h)
    simp only [cut,apply_ite Script.time,apply_ite Script.delivered,ite_apply]
    constructor
    · apply Measurable.ite (m.stop h)
      · simp [Script.time,Script.run]
      simp only [Script.time,Script.run,apply_ite Outcome.slots,
        apply_ite (Nat.cast : ℕ → ℝ),Outcome.thenRun,Nat.cast_add]
      exact Measurable.ite (j 0) (measurable_const.add r.1)
        (Measurable.ite (j 1) (measurable_const.add s.1) (measurable_const.add t.1))
    · apply Measurable.ite (m.stop h)
      · simp [Script.delivered,Script.run]
      simp only [Script.delivered,Script.run,apply_ite Outcome.wins,
        apply_ite (Nat.cast : ℕ → ℝ),Outcome.thenRun,Nat.cast_add]
      exact Measurable.ite (j 0) (measurable_const.add r.2)
        (Measurable.ite (j 1) (measurable_const.add s.2) (measurable_const.add t.2))

theorem Joint.product (m : Joint p) (a : Observable x) (n : ℕ) :
    Measurable (fun z : Ω × Y => ((p z.1).cut n []).time (x z.2)) ∧
    Measurable (fun z : Ω × Y => ((p z.1).cut n []).delivered (x z.2)) :=
  (m.comp measurable_fst).run (a.comp measurable_snd) n []

theorem path_time (p : Stopped X) (n : ℕ) (z : Multiset X) :
    (p.cut n []).time z ≤ n :=
  ((p.cut n []).time_le z).trans (Nat.cast_le.mpr (p.depth_cut _ _))

theorem path_delivered (p : Stopped X) (n : ℕ) (z : Multiset X) :
    (p.cut n []).delivered z ≤ n :=
  ((p.cut n []).wins_le z).trans (p.path_time n z)

theorem integral_of_cap {Y : Type} [MeasurableSpace Y] (π : Measure Y) [IsFiniteMeasure π]
    {f : Y → ℝ} (m : Measurable f) {n : ℕ} (a : ∀ y, 0 ≤ f y) (b : ∀ y, f y ≤ n) :
    Integrable f π :=
  Integrable.of_bound m.aestronglyMeasurable n (Filter.Eventually.of_forall fun y => by
    rw [Real.norm_of_nonneg (a y)]; exact b y)

end Stopped

theorem PoissonSample.randomized {μ : Measure X} [IsFiniteMeasure μ] {π : Measure Y}
    [IsProbabilityMeasure π] (l : PoissonSample μ π x)
    (ν : Measure Ω) [IsProbabilityMeasure ν] {p : Ω → Stopped X} (m : Stopped.Joint p) (n : ℕ) :
    40 * (∫ z, ((p z.1).cut n []).delivered (x z.2) ∂ν.prod π) ≤
      21 * (∫ z, ((p z.1).cut n []).time (x z.2) ∂ν.prod π) := by
  have a := m.product l.observable n
  have t := Stopped.integral_of_cap (ν.prod π) a.1
    (fun z => Script.time_nn _ _) (fun z => (p z.1).path_time n (x z.2))
  have d := Stopped.integral_of_cap (ν.prod π) a.2
    (fun z => Script.wins_nn _ _) (fun z => (p z.1).path_delivered n (x z.2))
  rw [integral_prod _ d,integral_prod _ t,← integral_const_mul,← integral_const_mul]
  exact integral_mono (d.integral_prod_left.const_mul 40) (t.integral_prod_left.const_mul 21)
    (fun ω => l.stopped (p ω) n)

#print axioms PoissonSample.randomized
end
end Aloha.Reference
