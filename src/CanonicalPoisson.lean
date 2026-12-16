import PacketSample

/-! A concrete Poisson point process on any finite measure space.
Realizations keep an ordering just for the probability construction.
The policy only receives the ternary feedback on the multiset. -/
namespace Aloha.Reference
open MeasureTheory Access Poisson Finset
open scoped ENNReal Classical
noncomputable section

variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω]
variable {Y : Type} [MeasurableSpace Y]

theorem Observable.cylinder {x : Y → Multiset X} (m : Observable x)
    {K : Type} [Fintype K] (P : Poisson.Partition X K) (f : Multiset K → ℝ) :
    Measurable (fun y => f ((x y).map P.tag)) := by
  let _ : MeasurableSpace (Multiset K) := ⊤
  have t : Measurable (fun y => (x y).map P.tag) := by
    apply measurable_to_countable
    intro z
    have e (k : K) (y : Y) : ((x y).map P.tag).count k =
        (takeSet {i | P.tag i = k} (x y)).card := by
      rw [Multiset.count_eq_card_filter_eq,Multiset.filter_map,Multiset.card_map]
      apply congrArg Multiset.card
      exact filter_agree fun _ => eq_comm
    have u : {y | (x y).map P.tag = (x z).map P.tag} = ⋂ k : K,
        {y | (takeSet {i | P.tag i = k} (x y)).card = ((x z).map P.tag).count k} := by
      ext y
      simp only [Set.mem_ofPred_eq,Multiset.ext,e,Set.mem_iInter]
    change MeasurableSet {y | (x y).map P.tag = (x z).map P.tag}
    rw [u]
    exact MeasurableSet.iInter fun k => measurableSet_eq_fun (m _ (P.fiber k)) measurable_const
  exact (measurable_from_top (f := f)).comp t

theorem Observable.integrable {x : Y → Multiset X} (m : Observable x)
    {K : Type} [Fintype K] (P : Poisson.Partition X K) {f : Multiset K → ℝ}
    (b : Bdd f) (π : Measure Y) [IsFiniteMeasure π] :
    Integrable (fun y => f ((x y).map P.tag)) π := by
  obtain ⟨B,_,u⟩ := b
  exact Integrable.of_bound (m.cylinder P f).aestronglyMeasurable B
    (Filter.Eventually.of_forall fun _ => by rw [Real.norm_eq_abs]; exact u _)
end
end Aloha.Reference

namespace Aloha.Reference
open MeasureTheory Access Poisson Finset
open scoped ENNReal Classical
noncomputable section

variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω]
variable {Y : Type} [MeasurableSpace Y]

namespace Canonical
open Filter
open Real (exp exp_neg exp_pos)

abbrev VectorSample (X : Type) := Σ n : ℕ, Fin n → X

def packets (x : VectorSample X) : Multiset X := cloud univ x.2

theorem inject_meas (n : ℕ) :
    Measurable (@Sigma.mk ℕ (fun j => Fin j → X) n) :=
  measurable_iff_le_map.mpr (iInf_le _ n)

theorem observed (X : Type) [MeasurableSpace X] : Observable (packets (X := X)) := by
  intro S s T t
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro n
  have u : Measurable (fun a : Fin n → X => (takeSet S (cloud univ a)).card) := by
    simp only [takeSet,cloud_filter,cloud_card,Finset.card_filter]
    refine Finset.measurable_fun_sum _ fun i _ => Measurable.ite ?_ measurable_const measurable_const
    exact (measurable_pi_apply (X := fun _ : Fin n => X) i) s
  exact u t

variable (μ : Measure X) [IsFiniteMeasure μ]

def vectors : Measure (VectorSample X) :=
  Measure.sum fun n => ENNReal.ofReal (exp (-μ.real Set.univ) / (n.factorial:ℝ)) •
    (samples μ n).map (Sigma.mk n)

instance probability : IsProbabilityMeasure (vectors μ) := by
  let A := μ.real Set.univ
  have an : 0 ≤ A := measureReal_nonneg
  have t : HasSum (fun n => exp (-A) * coeff A n) 1 := by
    have r := (Volume.expSeries A).mul_left (exp (-A))
    rw [exp_neg,inv_mul_cancel₀ (exp_pos A).ne',← exp_neg] at r
    exact r
  have e : (1:ℝ≥0∞) = ∑' n, ENNReal.ofReal (exp (-A) * coeff A n) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by unfold coeff; positivity) t.summable,
      t.tsum_eq,ENNReal.ofReal_one]
  constructor
  rw [vectors,Measure.sum_apply _ MeasurableSet.univ,e]
  apply tsum_congr; intro n
  rw [Measure.smul_apply,smul_eq_mul,Measure.map_apply (inject_meas n) MeasurableSet.univ,
    Set.preimage_univ,samples,Measure.pi_univ,prod_const,card_univ,Fintype.card_fin]
  rw [show μ Set.univ = ENNReal.ofReal A from
    (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm,
    ← ENNReal.ofReal_pow an,← ENNReal.ofReal_mul (by positivity)]
  unfold A coeff
  congr 1
  ring

theorem law : PoissonSample μ (vectors μ) packets := by
  refine ⟨observed X,?_⟩
  intro K _ P f b
  have v := (observed X).integrable P b (vectors μ)
  have m := (observed X).cylinder P f
  rw [vectors,integral_sum_measure v,avg,U,← tsum_mul_left]
  apply tsum_congr; intro n
  rw [integral_smul_measure,smul_eq_mul,ENNReal.toReal_ofReal (by positivity),
    integral_map (inject_meas n).aemeasurable m.aestronglyMeasurable,← P.level_eq μ,
    P.sample_level μ,P.mass μ]
  change exp (-μ.real Set.univ) / (n.factorial:ℝ) *
    (∫ x, f ((cloud univ x).map P.tag) ∂samples μ n) = _
  ring

#print axioms probability
#print axioms law
end Canonical
end
end Aloha.Reference
