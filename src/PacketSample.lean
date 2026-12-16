import StoppedSeed

/-! A finite point process, specified by its ordinary Poisson law on
every finite measurable partition. There is no assumption involving
a policy, its stopping rule, or the distribution of its output. -/
namespace Aloha.Reference
open MeasureTheory Access Poisson Finset
open scoped ENNReal Classical
noncomputable section

variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω]
variable {Y : Type} [MeasurableSpace Y]

def Observable (x : Y → Multiset X) : Prop :=
  ∀ S : Set X, MeasurableSet S → Measurable (fun y => (takeSet S (x y)).card)

structure PoissonSample (μ : Measure X) (π : Measure Y) (x : Y → Multiset X) : Prop where
  observable : Observable x
  law : ∀ {K : Type} [Fintype K] (P : Poisson.Partition X K) (f : Multiset K → ℝ), Bdd f →
    (∫ y, f ((x y).map P.tag) ∂π) = avg (P.w μ) f

variable {μ : Measure X} {π : Measure Y} {x : Y → Multiset X}

theorem Observable.card (m : Observable x) : Measurable (fun y => (x y).card) := by
  simpa only [take_all] using m _ MeasurableSet.univ

theorem Observable.restrict (m : Observable x) {S : Set X} (s : MeasurableSet S) :
    Observable (fun y => takeSet S (x y)) := by
  intro T t
  simp only [take_take]
  exact m _ (s.inter t)

/-- The counting measure includes all occurrences, even at atoms. -/
def counting (z : Multiset X) : Measure X := (z.map Measure.dirac).sum

theorem counting_apply (z : Multiset X) {S : Set X} (h : MeasurableSet S) :
    counting z S = ((takeSet S z).card : ℝ≥0∞) := by
  induction z using Multiset.induction_on with
  | empty => simp [counting,takeSet]
  | cons a z ih =>
    rw [counting,Multiset.map_cons,Multiset.sum_cons,Measure.add_apply,
      Measure.dirac_apply' _ h,show (z.map Measure.dirac).sum S = _ from ih,take_cons]
    by_cases q : a ∈ S <;> simp [q,add_comm]

theorem Observable.section_measure (m : Observable x) {S : Set (Ω × X)}
    (h : MeasurableSet S) :
    Measurable (fun z : Ω × Y => counting (x z.2) (Prod.mk z.1 ⁻¹' S)) := by
  have g (T : Set X) (ht : MeasurableSet T) :
      Measurable (fun z : Ω × Y => counting (x z.2) T) := by
    simp only [counting_apply _ ht]
    exact (measurable_of_countable (fun n : ℕ => (n:ℝ≥0∞))).comp ((m T ht).comp measurable_snd)
  induction S, h using MeasurableSpace.induction_on_inter generateFrom_prod.symm isPiSystem_prod with
  | empty => simp
  | basic S hs =>
    obtain ⟨A,ma,T,mt,rfl⟩ := hs
    have e (z : Ω × Y) : counting (x z.2) (Prod.mk z.1 ⁻¹' (A ×ˢ T)) =
        if z.1 ∈ A then counting (x z.2) T else 0 := by
      by_cases a : z.1 ∈ A <;> simp [a]
    simp only [e]
    exact Measurable.ite (measurable_fst ma) (g T mt) measurable_const
  | compl S hs ih =>
    have ne (z : Ω × Y) : counting (x z.2) (Prod.mk z.1 ⁻¹' S) ≠ ∞ := by
      rw [counting_apply _ (measurable_prodMk_left hs)]
      finiteness
    simp only [Set.preimage_compl,measure_compl (measurable_prodMk_left hs) (ne _)]
    exact (g _ MeasurableSet.univ).sub ih
  | iUnion f fd fm ih =>
    have e (z : Ω × Y) : counting (x z.2) (Prod.mk z.1 ⁻¹' ⋃ i, f i) =
        ∑' i, counting (x z.2) (Prod.mk z.1 ⁻¹' f i) := by
      rw [Set.preimage_iUnion,measure_iUnion]
      exacts [fd.mono fun _ _ h => Disjoint.preimage _ h,fun i => measurable_prodMk_left (fm i)]
    simp only [e]
    exact Measurable.tsum ih

theorem Observable.joint (m : Observable x) {S : Set (Ω × X)} (h : MeasurableSet S) :
    Measurable (fun z : Ω × Y => (takeSet (Prod.mk z.1 ⁻¹' S) (x z.2)).card) := by
  let f := fun z : Ω × Y => (takeSet (Prod.mk z.1 ⁻¹' S) (x z.2)).card
  have t : Measurable (fun z => (f z : ℝ≥0∞)) := by
    have a := m.section_measure h
    simp only [counting_apply _ (measurable_prodMk_left h)] at a
    exact a
  apply measurable_to_countable
  intro z
  have a : MeasurableSet {y | (f y : ℝ≥0∞) = (f z : ℝ≥0∞)} :=
    measurableSet_eq_fun t measurable_const
  simp only [Nat.cast_inj] at a
  exact a

namespace PoissonSample
variable [IsFiniteMeasure μ] (l : PoissonSample μ π x)
include l

theorem elapsed (p : Stopped X) (n : ℕ) :
    (∫ y, (p.cut n []).time (x y) ∂π) = p.elapsed μ n := by
  let I := words [] n
  let a := Finset.Subset.refl I
  rw [(p.at_partition μ a).1,p.factor _ _ a]
  simp only [Script.time_read]
  exact l.law (p.plan.mask I) _ (Script.time_bdd _)

theorem successes (p : Stopped X) (n : ℕ) :
    (∫ y, (p.cut n []).delivered (x y) ∂π) = p.successes μ n := by
  let I := words [] n
  let a := Finset.Subset.refl I
  rw [(p.at_partition μ a).2,p.factor _ _ a]
  simp only [Script.delivered_read]
  exact l.law (p.plan.mask I) _ (Script.wins_bdd _)

theorem stopped (p : Stopped X) (n : ℕ) :
    40 * (∫ y, (p.cut n []).delivered (x y) ∂π) ≤
      21 * (∫ y, (p.cut n []).time (x y) ∂π) := by
  rw [l.elapsed,l.successes]
  exact p.finite_bound μ n

#print axioms stopped
end PoissonSample
end
end Aloha.Reference
