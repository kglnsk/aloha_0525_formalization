import CausalProbability

/-! Explicit online randomized protocols. The position x is measured
in unit-intensity coordinates. The input of slot k+1 is [0,r(k+1)).
The gate also sets every pre-arrival attempt probability to zero. -/
namespace Aloha.Reference
open MeasureTheory Access Poisson Finset
open scoped ENNReal Classical
noncomputable section

variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω]
variable {Y : Type} [MeasurableSpace Y]

open Filter

namespace Adaptive
variable (g : Adaptive Ω ℝ) (r : ℝ)

def ready (r : ℝ) (h : History) := Set.Ico 0 (r*(h.length+1))

def gated : Adaptive Ω ℝ where
  prob ω h b x := if x ∈ ready r h then g.prob ω h b x else 0
  range ω h b x := by split; exact g.range ω h b x; simp
  measurable h b := Measurable.ite (measurable_snd measurableSet_Ico)
      (g.measurable h b) measurable_const

/-- An empty system at time zero. Transmission is permitted only
after arrival. The extra intersection enforces causality even on
null tapes whose entries could be negative. -/
def onlinePolicy (ω : Ω) : Policy (ℝ × Tape) where
  query h := (Prod.fst ⁻¹' ready r h) ∩ ((g.gated r).policy ω).query h
  measurable h := (measurable_fst measurableSet_Ico).inter
    (((g.gated r).policy ω).measurable h)

def online (ω : Ω) := Stopped.continuous (g.onlinePolicy r ω)

theorem online_joint : Stopped.Joint (g.online r) where
  query h := (measurable_snd.fst measurableSet_Ico).inter ((g.gated r).queries h)
  stop _ := MeasurableSet.empty

theorem online_causal : Causal (g.online r) r := by
  intro ω h z a
  exact Set.Ico_subset_Icc_self a.1

theorem eligible (ω : Ω) (h : History) (b : List Bool) {x : ℝ} (a : x ∈ ready r h) :
    coins {u | (g.gated r).localHist ω x u h = b ∧ (x,u) ∈ (g.onlinePolicy r ω).query h} =
      coins {u | (g.gated r).localHist ω x u h = b} * ENNReal.ofReal (g.prob ω h b x) := by
  have e : (g.gated r).prob ω h b x = g.prob ω h b x := if_pos a
  simpa only [onlinePolicy,Set.mem_inter_iff,Set.mem_preimage,a,true_and,e] using
    (g.gated r).transmission ω x h b

theorem stable {π : Measure Y} [IsProbabilityMeasure π] (F : HalfLine coins π)
    (ν : Measure Ω) [IsProbabilityMeasure ν] (hr : 0 ≤ r)
    (s : F.smallInProbability ν (g.online r) r) : r ≤ 21/40 :=
  F.stable_probability ν (g.online_joint r) hr (g.online_causal r) s

/-- A constant attempt probability, including the endpoint rules. -/
def persistent (Ω : Type) [MeasurableSpace Ω] (p : ℝ) (v : p ∈ Set.Icc (0:ℝ) 1) :
    Adaptive Ω ℝ where
  prob _ _ _ _ := p
  range _ _ _ _ := v
  measurable _ _ := measurable_const

theorem persistent_query {p : ℝ} (v : p ∈ Set.Icc (0:ℝ) 1) (ω : Ω)
    (h : History) (x : ℝ) (u : Tape) :
    (x,u) ∈ ((persistent Ω p v).online r ω).plan.query h ↔
      x ∈ ready r h ∧ u h.length < p := by
  by_cases a : x ∈ ready r h <;>
    simp [online,Stopped.continuous,onlinePolicy,policy,send,gated,persistent,a]

theorem persistent_bound {π : Measure Y} [IsProbabilityMeasure π] (F : HalfLine coins π)
    (ν : Measure Ω) [IsProbabilityMeasure ν] (hr : 0 ≤ r)
    {p : ℝ} (v : p ∈ Set.Icc (0:ℝ) 1)
    (s : F.smallInProbability ν ((persistent Ω p v).online r) r) : r ≤ 21/40 :=
  (persistent Ω p v).stable r F ν hr s

#print axioms eligible
#print axioms persistent_bound
end Adaptive
end
end Aloha.Reference
