import PrivateRandom
import Mathlib.Probability.Independence.InfinitePi

/-! Each packet carries an iid stream. Its next coordinate is
independent of every event determined by earlier coordinates. -/
namespace Aloha.Reference
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal
noncomputable section

abbrev Tape := ℕ → ℝ

def uniform01 : Measure ℝ := intervalIntensity 1

instance uniform01_probability : IsProbabilityMeasure uniform01 :=
  ⟨by rw [uniform01, interval_mass, ENNReal.ofReal_one]⟩

abbrev coins : Measure Tape := Measure.infinitePi fun _ : ℕ => uniform01

theorem uniform01_lt {p : ℝ} (hp : p ≤ 1) :
    uniform01 (Set.Iio p) = ENNReal.ofReal p := by
  rw [uniform01, intervalIntensity, Measure.restrict_apply measurableSet_Iio]
  have e : Set.Iio p ∩ Set.Icc (0 : ℝ) 1 = Set.Ico 0 p := by
    ext x; exact ⟨fun h => ⟨h.2.1,h.1⟩, fun h => ⟨h.2,h.1,h.2.le.trans hp⟩⟩
  rw [e, Real.volume_Ico, sub_zero]

theorem coins_iid : iIndepFun (fun k (u : Tape) => u k) coins :=
  iIndepFun_infinitePi (P := fun _ : ℕ => uniform01)
    (X := fun _ => @id ℝ) (fun _ => measurable_id)

theorem coin_lt (k : ℕ) {p : ℝ} (hp : p ≤ 1) :
    coins {u | u k < p} = ENNReal.ofReal p := by
  have hm : Measurable (fun u : Tape => u k) := measurable_pi_apply k
  change coins ((fun u : Tape => u k) ⁻¹' Set.Iio p) = _
  rw [← Measure.map_apply hm measurableSet_Iio, coins, Measure.infinitePi_map_eval,
    uniform01_lt hp]

/-- Factorisation, also valid when the conditioning event is null.
The past can use all of the first k real numbers, not only their bits. -/
theorem fresh (k : ℕ) (E : Set Tape) (m : MeasurableSet E)
    (past : ∀ u v : Tape, (∀ i < k, u i = v i) → (u ∈ E ↔ v ∈ E))
    {p : ℝ} (hp : p ≤ 1) :
    coins (E ∩ {u | u k < p}) = coins E * ENNReal.ofReal p := by
  let extend := fun x : (range k → ℝ) => fun i : ℕ =>
    if h : i ∈ range k then x ⟨i,h⟩ else 0
  have em : Measurable extend := by
    apply measurable_pi_lambda
    intro i
    by_cases h : i ∈ range k
    · simpa only [extend, dif_pos h] using
        (measurable_pi_apply (X := fun _ : range k => ℝ) (⟨i,h⟩ : range k))
    · simp only [extend, dif_neg h]; exact measurable_const
  have e : (fun (u : Tape) (i : range k) => u i) ⁻¹' (extend ⁻¹' E) = E := by
    ext u
    apply past _ u
    intro i hi
    simp [extend, hi]
  have hi := coins_iid.indepFun_finset (range k) {k}
    (disjoint_singleton_right.mpr notMem_range_self) (fun i => measurable_pi_apply i)
  let a : ({k} : Finset ℕ) := ⟨k, mem_singleton_self _⟩
  have h := (hi.comp measurable_id (measurable_pi_apply a)).measure_inter_preimage_eq_mul
    (extend ⁻¹' E) (Set.Iio p) (em m) measurableSet_Iio
  change coins (((fun (u : Tape) (i : range k) => u i) ⁻¹' (extend ⁻¹' E)) ∩
    {u | u k < p}) =
    coins ((fun (u : Tape) (i : range k) => u i) ⁻¹' (extend ⁻¹' E)) *
      coins {u | u k < p} at h
  rw [e, coin_lt k hp] at h
  exact h

#print axioms fresh
end
end Aloha.Reference
