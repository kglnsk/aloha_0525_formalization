import FreshCoordinate
import HalfLineRate

/-! Independent Poisson inputs on (k,k+1], for k = 0,1,...,
are combined into one common realization of all integer windows. -/
namespace Aloha.Reference
open MeasureTheory Access Poisson Finset
open scoped ENNReal Classical
noncomputable section

variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω]
variable {Y : Type} [MeasurableSpace Y]

namespace Canonical
open Filter
open Real (exp exp_neg exp_pos)

variable {U : Type} [MeasurableSpace U] (ρ : Measure U) [IsProbabilityMeasure ρ]

def strip (U : Type) (k : ℕ) : Set (ℝ × U) :=
  Prod.fst ⁻¹' Set.Ioc (k:ℝ) (k+1)

abbrev piece (k : ℕ) := (volume.restrict (Set.Ioc (k:ℝ) (k+1))).prod ρ

theorem restrict_first (S : Set ℝ) :
    (volume.prod ρ).restrict (Prod.fst ⁻¹' S) = (volume.restrict S).prod ρ := by
  rw [show (Prod.fst ⁻¹' S : Set (ℝ × U)) = S ×ˢ Set.univ by ext; simp,
    ← Measure.prod_restrict,Measure.restrict_univ]

theorem piece_step (k : ℕ) : (intervalIntensity k).prod ρ + piece ρ k =
    (intervalIntensity (k+1)).prod ρ := by
  have d : Disjoint (Set.Icc 0 (k:ℝ)) (Set.Ioc k (k+1:ℝ)) :=
    Set.disjoint_left.mpr fun _ a b => (not_lt.mpr a.2 b.1)
  simp only [piece,intervalIntensity]
  rw [← Measure.add_prod,← Measure.restrict_union d measurableSet_Ioc,
    Set.Icc_union_Ioc_eq_Icc (by positivity) (by linarith)]

abbrev stripLaw (k : ℕ) := vectors (piece ρ k)
abbrev space (U : Type) := ℕ → VectorSample (ℝ × U)
abbrev stream := Measure.infinitePi (stripLaw ρ)

def points (k : ℕ) (y : VectorSample (ℝ × U)) := takeSet (strip U k) (packets y)

theorem one_strip (k : ℕ) : PoissonSample (piece ρ k) (stripLaw ρ k) (points k) := by
  have l := (law (piece ρ k)).restrict (show MeasurableSet (strip U k) from
    measurable_fst measurableSet_Ioc)
  have e : (piece ρ k).restrict (strip U k) = piece ρ k := by
    have d : piece ρ k = (volume.prod ρ).restrict (strip U k) :=
      (restrict_first ρ _).symm
    rw [d,Measure.restrict_restrict_of_subset (Set.Subset.refl _)]
  rw [e] at l
  exact l

def prefixAt : ℕ → space U → Multiset (ℝ × U)
  | 0, _ => 0
  | k+1, y => prefixAt k y + points k (y k)

omit [MeasurableSpace U] in
theorem consistent {k n : ℕ} (a : n ≤ k) (y : space U) (v : VectorSample (ℝ × U)) :
    prefixAt n (overwrite k (y,v)) = prefixAt n y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [prefixAt,prefixAt,ih (by omega)]
    simp [overwrite,Function.update_of_ne (by omega : n ≠ k)]

theorem prefix_law (n : ℕ) : PoissonSample ((intervalIntensity n).prod ρ) (stream ρ)
    (prefixAt (U := U) n) := by
  induction n with
  | zero =>
    have e : intervalIntensity 0 = 0 := by
      rw [intervalIntensity,Measure.restrict_eq_zero]
      simp
    rw [Nat.cast_zero,e,Measure.zero_prod]
    exact PoissonSample.empty _
  | succ n ih =>
    rw [Nat.cast_succ,← piece_step]
    have o : Observable (prefixAt (U := U) (n+1)) := by
      intro S m
      simp only [prefixAt,takeSet,Multiset.filter_add,Multiset.card_add]
      exact (ih.observable S m).add (((one_strip ρ n).observable S m).comp (measurable_pi_apply n))
    apply descend o (replace_one (stripLaw ρ) n)
    have e : (fun z : space U × VectorSample (ℝ × U) => prefixAt (n+1) (overwrite n z)) =
        fun z => prefixAt n z.1 + points n z.2 := by
      funext ⟨y,v⟩
      rw [prefixAt,consistent (le_refl n)]
      simp [overwrite]
    rw [e]
    exact ih.join (one_strip ρ n)

#print axioms prefix_law
end Canonical
end
end Aloha.Reference
