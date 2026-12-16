import HalfLineRate

/-! No look-ahead. For a run starting empty in the first slot, all
queries up to time t can use only arrivals up to λ t in the unit-rate
coordinate. Endpoints are included, which only relaxes the rule. -/
namespace Aloha.Reference
open MeasureTheory Access Poisson Finset
open scoped ENNReal Classical
noncomputable section

variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω]
variable {Y : Type} [MeasurableSpace Y]

namespace Stopped
variable (p : Stopped X)

/-- If all queries are confined to S, points outside S cannot affect
any of the responses, including the decision to stop. -/
theorem confined (n : ℕ) (h : History) (S : Set X)
    (a : ∀ j ∈ words h n, p.plan.query j ⊆ S) (x : Multiset X) :
    (p.cut n h).run (takeSet S x) = (p.cut n h).run x := by
  induction n generalizing h x with
  | zero => rfl
  | succ n ih =>
    have u (r : Reply) : ∀ j ∈ words (r::h) n, p.plan.query j ⊆ S := by
      intro j hj; apply a; cases r <;> simp [words,hj]
    have e : takeSet (p.plan.query h) (takeSet S x) = takeSet (p.plan.query h) x := by
      rw [take_take,Set.inter_eq_self_of_subset_right (a h (by simp [words]))]
    have d : takeSet (p.plan.query h)ᶜ (takeSet S x) = takeSet S (takeSet (p.plan.query h)ᶜ x) := by
      rw [take_take,take_take,Set.inter_comm]
    rw [cut]
    split
    · rfl
    simp only [Script.run,e,d,ih _ (u .idle),ih _ (u .success),ih _ (u .collision)]

theorem word_length {n : ℕ} {h j : History} (m : j ∈ words h n) :
    j.length < h.length + n := by
  induction n generalizing h with
  | zero => simp [words] at m
  | succ n ih =>
    simp only [words,mem_insert,mem_union] at m
    rcases m with e|((t|t)|t)
    · rw [e]; omega
    all_goals have := ih t; simp only [List.length_cons] at this; omega

/-- A plan that always uses the next slot. A deliberate idle slot
is represented by an empty query. -/
def continuous (q : Policy X) : Stopped X := ⟨q,fun _ => False⟩

end Stopped

variable {U : Type} [MeasurableSpace U]

def Causal (p : Ω → Stopped (ℝ × U)) (r : ℝ) :=
  ∀ ω h, (p ω).plan.query h ⊆ window U (r*(h.length+1))

end
end Aloha.Reference

namespace Aloha.Reference
open MeasureTheory Access Poisson Finset
open scoped ENNReal Classical
noncomputable section

variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω]
variable {Y : Type} [MeasurableSpace Y]

open Filter Topology
variable {U : Type} [MeasurableSpace U] {ρ : Measure U} {π : Measure Y}
  [IsProbabilityMeasure ρ] [IsProbabilityMeasure π]

namespace HalfLine
variable (F : HalfLine ρ π) (ν : Measure Ω) [IsProbabilityMeasure ν]

variable {p : Ω → Stopped (ℝ × U)} {r : ℝ}

def arrivals (r : ℝ) (t : ℕ) (z : Ω × Y) : ℝ := (F.packets (r*t) z.2).card
def backlog (p : Ω → Stopped (ℝ × U)) (r : ℝ) (t : ℕ) (z : Ω × Y) :=
  F.arrivals r t z - F.source.output p t z

omit [MeasurableSpace Ω] [IsProbabilityMeasure π] in
theorem causal_run (hr : 0 ≤ r) (a : Causal p r) (t : ℕ) (z : Ω × Y) :
    F.source.output p t z = ((p z.1).cut t []).delivered (F.packets (r*t) z.2) := by
  have b : ∀ j ∈ words [] t, (p z.1).plan.query j ⊆ window U (r*t) := by
    intro j hj
    have d : (j.length:ℝ)+1 ≤ t := by
      have u := Stopped.word_length hj
      rw [List.length_nil,zero_add] at u
      exact_mod_cast u
    exact (a z.1 j).trans (Set.preimage_mono (Set.Icc_subset_Icc_right
      (mul_le_mul_of_nonneg_left d hr)))
  have ev : ∀ᶠ i : ℕ in atTop, r*t ≤ (i:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  obtain ⟨i,hi,_,d⟩ := (ev.and ((p z.1).finite_path _ (F.source.increasing z.2) t)).exists
  rw [← F.restrict hi,Script.delivered,(p z.1).confined _ _ _ b]
  exact d.symm

omit [MeasurableSpace Ω] [IsProbabilityMeasure π] in
theorem backlog_bounds (hr : 0 ≤ r) (a : Causal p r) (t : ℕ) (z : Ω × Y) :
    0 ≤ F.backlog p r t z ∧ F.backlog p r t z ≤ F.arrivals r t z := by
  rw [backlog,F.causal_run hr a]
  exact ⟨sub_nonneg.mpr (Script.count_le _ _),sub_le_self _ (Script.wins_nn _ _)⟩

theorem arrivals_mean (hr : 0 ≤ r) (t : ℕ) :
    Integrable (F.arrivals (Ω := Ω) r t) (ν.prod π) ∧
      (∫ z, F.arrivals r t z ∂ν.prod π) = r*t := by
  have g := (F.law (r*t)).first
  refine ⟨g.1.comp_snd ν,?_⟩
  unfold arrivals
  rw [integral_fun_snd (fun y => ((F.packets (r*t) y).card : ℝ)),g.2,probReal_univ,one_smul,
    Measure.real,mark_mass,interval_mass,ENNReal.toReal_ofReal (by positivity)]

theorem arrivals_second (hr : 0 ≤ r) (t : ℕ) :
    Integrable (fun z : Ω × Y => (F.arrivals r t z)^2) (ν.prod π) ∧
      (∫ z, (F.arrivals r t z)^2 ∂ν.prod π) = (r*t)^2 + r*t := by
  have g := (F.law (r*t)).second
  refine ⟨g.1.comp_snd ν,?_⟩
  unfold arrivals
  rw [integral_fun_snd (fun y => ((F.packets (r*t) y).card : ℝ)^2),g.2,probReal_univ,one_smul,
    Measure.real,mark_mass,interval_mass,ENNReal.toReal_ofReal (by positivity)]

#print axioms causal_run
end HalfLine
end
end Aloha.Reference
