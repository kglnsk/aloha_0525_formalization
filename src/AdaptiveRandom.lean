import FreshCoins

/-! A packet can use its arrival position, the shared seed, the public
feedback and its own previous attempts. Both histories are newest first.
Policy.run intersects the query with the remaining region, so that a
delivered packet never transmits again. -/
namespace Aloha.Reference
open MeasureTheory
open scoped ENNReal Classical
noncomputable section

structure Adaptive (Ω X : Type) [MeasurableSpace Ω] [MeasurableSpace X] where
  prob : Ω → History → List Bool → X → ℝ
  range : ∀ ω h b x, prob ω h b x ∈ Set.Icc (0 : ℝ) 1
  measurable : ∀ h b, Measurable (fun z : Ω × X => prob z.1 h b z.2)

namespace Adaptive
variable {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] (g : Adaptive Ω X)

def localHist (ω : Ω) (x : X) (u : Tape) : History → List Bool
  | [] => []
  | _::h =>
    let b := localHist ω x u h
    decide (u h.length < g.prob ω h b x) :: b

def send (ω : Ω) (x : X) (u : Tape) (h : History) : Prop :=
  u h.length < g.prob ω h (g.localHist ω x u h) x

theorem past (ω : Ω) (x : X) (u v : Tape) (h : History)
    (e : ∀ i < h.length, u i = v i) :
    g.localHist ω x u h = g.localHist ω x v h := by
  induction h with
  | nil => rfl
  | cons r h ih =>
    rw [List.length_cons] at e
    simp only [localHist, ih (fun i hi => e i (Nat.lt_succ_of_lt hi)),
      e h.length (Nat.lt_succ_self _)]

theorem threshold (h : History) (b : List Bool) :
    MeasurableSet {z : Ω × X × Tape | z.2.2 h.length < g.prob z.1 h b z.2.1} := by
  apply measurableSet_lt
  · exact (measurable_pi_apply h.length).comp measurable_snd.snd
  · exact (g.measurable h b).comp (measurable_fst.prodMk measurable_snd.fst)

theorem history_fiber (h : History) (b : List Bool) :
    MeasurableSet {z : Ω × X × Tape | g.localHist z.1 z.2.1 z.2.2 h = b} := by
  induction h generalizing b with
  | nil => cases b <;> simp [localHist]
  | cons r h ih =>
    cases b with
    | nil => simp [localHist]
    | cons a b =>
      let S := {z : Ω × X × Tape | z.2.2 h.length < g.prob z.1 h b z.2.1}
      have e : {z : Ω × X × Tape | g.localHist z.1 z.2.1 z.2.2 (r::h) = a::b} =
          {z : Ω × X × Tape | g.localHist z.1 z.2.1 z.2.2 h = b} ∩
            (if a then S else Sᶜ) := by
        ext z
        by_cases he : g.localHist z.1 z.2.1 z.2.2 h = b <;>
          cases a <;> simp [localHist, S, he]
      rw [e]
      refine (ih b).inter ?_
      split
      · exact g.threshold h b
      · exact (g.threshold h b).compl

theorem joint (h : History) :
    MeasurableSet {z : Ω × X × Tape | g.send z.1 z.2.1 z.2.2 h} := by
  have e : {z : Ω × X × Tape | g.send z.1 z.2.1 z.2.2 h} =
      ⋃ b : List Bool, {z : Ω × X × Tape | g.localHist z.1 z.2.1 z.2.2 h = b} ∩
        {z : Ω × X × Tape | z.2.2 h.length < g.prob z.1 h b z.2.1} := by
    ext z; simp [send]
  rw [e]
  exact MeasurableSet.iUnion fun b => (g.history_fiber h b).inter (g.threshold h b)

def policy (ω : Ω) : Policy (X × Tape) where
  query h := {z | g.send ω z.1 z.2 h}
  measurable h := (g.joint h).preimage (measurable_prodMk_left (x := ω))

theorem queries : JointQueries g.policy := g.joint

/-- At every prescribed public word and every personal history, the
joint probability factors even for a null history and for p = 0 or 1. -/
theorem transmission (ω : Ω) (x : X) (h : History) (b : List Bool) :
    coins {u | g.localHist ω x u h = b ∧ (x,u) ∈ (g.policy ω).query h} =
      coins {u | g.localHist ω x u h = b} * ENNReal.ofReal (g.prob ω h b x) := by
  let E := {u | g.localHist ω x u h = b}
  have me : MeasurableSet E :=
    (g.history_fiber h b).preimage ((measurable_prodMk_left (x := ω)).comp
      (measurable_prodMk_left (x := x)))
  have e : {u | g.localHist ω x u h = b ∧ (x,u) ∈ (g.policy ω).query h} =
      E ∩ {u | u h.length < g.prob ω h b x} := by
    ext u
    by_cases q : g.localHist ω x u h = b <;> simp [policy, send, E, q]
  rw [e]
  exact fresh h.length E me (fun u v he => by simp [E, g.past ω x u v h he])
    (g.range ω h b x).2

theorem bound (μ : Measure X) [IsFiniteMeasure μ] (ν : Measure Ω) [IsProbabilityMeasure ν] :
    40 * μ Set.univ ≤ 21 * mixedTime (μ.prod coins) ν g.policy :=
  marked_bound μ coins ν g.policy g.queries

theorem interval (f : Adaptive Ω ℝ) (ν : Measure Ω) [IsProbabilityMeasure ν] (A : ℝ) :
    40 * ENNReal.ofReal A ≤ 21 * mixedTime ((intervalIntensity A).prod coins) ν f.policy :=
  private_interval coins ν A f.policy f.queries

#print axioms transmission
#print axioms interval
end Adaptive
end
end Aloha.Reference
