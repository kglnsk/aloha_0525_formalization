import CanonicalPoisson
import JointRun

/-! Restrictions, independent superposition and transport of point
processes proved from the finite-partition definition. -/
namespace Aloha.Reference
open MeasureTheory Access Poisson Finset
open scoped ENNReal Classical
noncomputable section

variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω]
variable {Y : Type} [MeasurableSpace Y]

namespace PoissonSample
variable {μ : Measure X} {π : Measure Y} {x : Y → Multiset X}

theorem transport (l : PoissonSample μ π x) {ν : Measure Ω}
    {f : Ω → Y} (p : MeasurePreserving f ν π) :
    PoissonSample μ ν (fun ω => x (f ω)) := by
  refine ⟨l.observable.comp p.measurable,?_⟩
  intro K _ P g b
  rw [← l.law P g b,← p.map_eq,integral_map p.measurable.aemeasurable
    (l.observable.cylinder P g).aestronglyMeasurable]

theorem empty (π : Measure Y) [IsProbabilityMeasure π] :
    PoissonSample (0 : Measure X) π (fun _ => 0) := by
  refine ⟨fun _ _ => measurable_const,?_⟩
  intro K _ P f _
  have g : P.w 0 = 0 := by ext; simp [Poisson.Partition.w,Measure.real]
  simp [avg,g,size,integral_const]

theorem restrict {S : Set X} (l : PoissonSample μ π x) (m : MeasurableSet S) :
    PoissonSample (μ.restrict S) π (fun y => takeSet S (x y)) := by
  refine ⟨l.observable.restrict m,?_⟩
  intro K _ P f b
  let Q : Poisson.Partition X (Option K) :=
    { tag := fun a => if a ∈ S then some (P.tag a) else none
      fiber := by
        rintro (_|k)
        · convert m.compl using 1; ext a; simp
        · convert m.inter (P.fiber k) using 1; ext a; simp }
  let u := fun k : Option K => k.elim 0 (P.w (μ.restrict S))
  let v := fun k : Option K => k.elim (Q.w μ none) (fun _ => 0)
  have e : Q.w μ = u + v := by
    funext k
    cases k with
    | none => simp [u,v]
    | some k =>
      have t : {a | Q.tag a = some k} = {a | P.tag a = k} ∩ S := by
        ext a; simp [Q,and_comm]
      simp only [Pi.add_apply,u,v,Option.elim_some,add_zero]
      rw [Poisson.Partition.w,t,Poisson.Partition.w,Measure.real,Measure.real,
        Measure.restrict_apply (P.fiber _)]
  have g (a : Multiset X) : (a.map Q.tag).filterMap id = (takeSet S a).map P.tag := by
    induction a using Multiset.induction_on with
    | empty => rfl
    | cons i a ih =>
      rw [Multiset.map_cons,take_cons]
      by_cases h : i ∈ S
      · have d : id (Q.tag i) = some (P.tag i) := if_pos h
        rw [Multiset.filterMap_cons_some _ _ _ d,ih,if_pos h,Multiset.map_cons]
      · have d : id (Q.tag i) = none := if_neg h
        rw [Multiset.filterMap_cons_none _ _ d,ih,if_neg h]
  simp_rw [← g]
  rw [l.law Q _ (b.comp (fun z : Multiset (Option K) => z.filterMap id)),e]
  have un : 0 ≤ u := by rintro (_|k); exact le_rfl; exact P.nn _ k
  have vn : 0 ≤ v := by rintro (_|k); exact Q.nn _ _; exact le_rfl
  have em : Embedded u (P.w (μ.restrict S)) some := fun g => by simp [u,Fintype.sum_option]
  apply part_mean un vn em id (fun _ => rfl) _ b
  rintro (_|k) h
  · rfl
  exact (h rfl).elim

theorem join [IsFiniteMeasure μ] [IsProbabilityMeasure π] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {w : Measure X} [IsFiniteMeasure w] {z : Ω → Multiset X}
    (l : PoissonSample μ π x) (r : PoissonSample w ν z) :
    PoissonSample (μ+w) (π.prod ν) (fun a => x a.1 + z a.2) := by
  have m : Observable (fun a : Y × Ω => x a.1 + z a.2) := by
    intro S h
    simp only [takeSet,Multiset.filter_add,Multiset.card_add]
    exact ((l.observable S h).comp measurable_fst).add ((r.observable S h).comp measurable_snd)
  refine ⟨m,?_⟩
  intro K _ P f b
  have e : P.w (μ+w) = P.w μ + P.w w := by
    funext k
    simp only [Poisson.Partition.w,Measure.real,Measure.add_apply,Pi.add_apply,
      ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top w _)]
  have u (a : Y) :
      (∫ c, f ((x a + z c).map P.tag) ∂ν) =
        avg (P.w w) (fun y => f ((x a).map P.tag + y)) := by
    simp only [Multiset.map_add]
    exact r.law _ _ (b.comp _)
  have h : Bdd (fun t => avg (P.w w) (fun y => f (t+y))) :=
    (bdd_const _).mul (bdd_split (P.nn _) b)
  rw [integral_prod _ (m.integrable P b _),e,avg_split (P.nn _) (P.nn _) b]
  simp only [u]
  exact l.law P _ h

#print axioms join
#print axioms restrict
end PoissonSample
end
end Aloha.Reference
