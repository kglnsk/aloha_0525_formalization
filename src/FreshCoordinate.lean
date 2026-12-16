import SampleOperations

/-! Replacing an unused coordinate of a product sample by an
independent draw leaves its law unchanged. -/
namespace Aloha.Reference
open MeasureTheory Access Poisson Finset
open scoped ENNReal Classical
noncomputable section

variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω]
variable {Y : Type} [MeasurableSpace Y]

namespace Canonical
open Filter
open Real (exp exp_neg exp_pos)

variable (p : ℕ → Measure Y) [∀ i, IsProbabilityMeasure (p i)]

def overwrite (k : ℕ) (z : (ℕ → Y) × Y) := Function.update z.1 k z.2

theorem overwrite_measurable (k : ℕ) :
    Measurable (overwrite (Y := Y) k) := by
  apply measurable_pi_lambda; intro j
  by_cases e : j = k
  · subst j; simpa only [overwrite,Function.update_self] using
      (measurable_snd : Measurable (Prod.snd : (ℕ → Y) × Y → Y))
  · simp only [overwrite,Function.update_of_ne e]
    exact (measurable_pi_apply j).comp measurable_fst

theorem replace_one (k : ℕ) :
    MeasurePreserving (overwrite k) ((Measure.infinitePi p).prod (p k)) (Measure.infinitePi p) := by
  refine ⟨overwrite_measurable k,Measure.eq_infinitePi p ?_⟩
  intro s t ht
  rw [Measure.map_apply (overwrite_measurable k) (MeasurableSet.pi s.countable_toSet
    (fun i _ => ht i))]
  by_cases h : k ∈ s
  · have e : overwrite k ⁻¹' (s : Set ℕ).pi t =
        ((↑(s.erase k) : Set ℕ).pi t) ×ˢ t k := by
      ext z
      simp only [Set.mem_preimage,Set.mem_prod,Set.mem_pi,Finset.mem_coe,mem_erase]
      constructor
      · intro a
        exact ⟨fun i b => by simpa [overwrite,b.1] using a i b.2,
          by simpa [overwrite] using a k h⟩
      rintro ⟨a,b⟩ i u
      by_cases v : i = k
      · subst i; simpa [overwrite]
      · simpa [overwrite,v] using a i ⟨v,u⟩
    rw [e,Measure.prod_prod,Measure.infinitePi_pi p (fun i _ => ht i),prod_erase_mul _ _ h]
  · have e : overwrite k ⁻¹' (s : Set ℕ).pi t = (s : Set ℕ).pi t ×ˢ Set.univ := by
      ext z
      simp only [Set.mem_preimage,Set.mem_prod,Set.mem_pi,Finset.mem_coe,Set.mem_univ,and_true]
      have g (i : ℕ) (a : i ∈ s) : overwrite k z i = z.1 i :=
        Function.update_of_ne (by rintro rfl; contradiction) _ _
      exact ⟨fun a i hi => by rw [← g i hi]; exact a i hi,
        fun a i hi => by rw [g i hi]; exact a i hi⟩
    rw [e,Measure.prod_prod,Measure.infinitePi_pi p (fun i _ => ht i),measure_univ,mul_one]

theorem descend {ν : Measure Ω} {π : Measure Y} {μ : Measure X}
    {f : Ω → Y} {x : Y → Multiset X} (m : Observable x)
    (u : MeasurePreserving f ν π) (l : PoissonSample μ ν (fun ω => x (f ω))) :
    PoissonSample μ π x := by
  refine ⟨m,?_⟩
  intro K _ P g b
  rw [← u.map_eq,integral_map u.measurable.aemeasurable (m.cylinder P g).aestronglyMeasurable]
  exact l.law P g b

#print axioms replace_one
end Canonical
end
end Aloha.Reference
