import AlohaBound
import Lean

/-! Reject any nonstandard axiom attached to a declaration in the
project namespace, including auxiliary declarations and definitions. -/
open Lean in
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  let mut thms : Nat := 0
  let mut ax : NameSet := {}
  for (n, ci) in env.constants do
    if (`Aloha).isPrefixOf n then
      count := count + 1
      if ci.isTheorem then thms := thms + 1
      for a in ← collectAxioms n do
        unless a == `propext || a == `Classical.choice || a == `Quot.sound do
          throwError "Unexpected axiom {a} in {n}"
        ax := ax.insert a
  if count == 0 then throwError "No Aloha declarations found"
  logInfo m!"Checked {count} declarations in Aloha, including {thms} theorem declarations."
  logInfo m!"All transitive axioms: {ax.toArray.qsort Name.lt}"

#print axioms Aloha.Time.exchangeFunding
#print axioms Aloha.Time.chargeTable
#print axioms Aloha.Time.markedDRefined
#print axioms Aloha.TwoClasses.twoGroup
#print axioms Aloha.Groups.triangleCost
#print axioms Aloha.Volume.oldCollision
#print axioms Aloha.Graph.quadratic
#print axioms Aloha.Shape.cut
#print axioms Aloha.Shape.idleVertex
#print axioms Aloha.Shape.busyVertex
#print axioms Aloha.Shape.Special.vertex
#print axioms Aloha.Numeric.checked
#print axioms Aloha.Witness.exact_table
#print axioms Aloha.Tests.allPanels
#print axioms Aloha.Pricing.cover
#print axioms Aloha.Pricing.witnessMatrices
#print axioms Aloha.Pricing.graphPrice
#print axioms Aloha.Pricing.specialGraph
#print axioms Aloha.ExpBox.enclosure
#print axioms Aloha.Normal.logNode
#print axioms Aloha.Normal.budgetPanel
#print axioms Aloha.Normal.gainPanel
#print axioms Aloha.Normal.bits_range
#print axioms Aloha.Bern.Represents.nonpositive
#print axioms Aloha.Bern.Expr.certified
#print axioms Aloha.Tests.scalarPolynomials
#print axioms Aloha.TestProof.truePrices
#print axioms Aloha.TestProof.freePanel
#print axioms Aloha.TestProof.mixedPanel
#print axioms Aloha.TestProof.interior
#print axioms Aloha.Tail.small
#print axioms Aloha.Tail.large
#print axioms Aloha.Certificate.measurable
#print axioms Aloha.Certificate.full
#print axioms Aloha.Certificate.numerical
#print axioms Aloha.Reference.submass
#print axioms Aloha.Bits.kraft
#print axioms Aloha.Clock.debit
#print axioms Aloha.Info.Cells.pins
#print axioms Aloha.Info.Cells.terminalGain
#print axioms Aloha.Poisson.split
#print axioms Aloha.Poisson.admissible_masses
#print axioms Aloha.Poisson.conditional
#print axioms Aloha.Reference.Tree.submass
#print axioms Aloha.Poisson.success_lower
#print axioms Aloha.Reference.Word.actual
#print axioms Aloha.Reference.Tree.information
#print axioms Aloha.Reference.Word.same_width
#print axioms Aloha.Reference.Frontier.information
#print axioms Aloha.Reference.Frontier.base_score
#print axioms Aloha.Reference.scalar_link
#print axioms Aloha.Reference.Tree.score_horizon
#print axioms Aloha.Reference.Frontier.Integrable.reduce
#print axioms Aloha.Poisson.Partition.expectation
#print axioms Aloha.Reference.Policy.render
#print axioms Aloha.Reference.Policy.prob
#print axioms Aloha.Reference.Policy.duration
#print axioms Aloha.Reference.Policy.reduce
#print axioms Aloha.Reference.FiniteEstimate.randomized
#print axioms Aloha.Poisson.mecke
#print axioms Aloha.Poisson.mecke_two
#print axioms Aloha.Geometry.Log.law
#print axioms Aloha.Geometry.Box.integration
#print axioms Aloha.Geometry.Band.cover
#print axioms Aloha.Geometry.Log.extended
#print axioms Aloha.Geometry.Log.table
#print axioms Aloha.Reference.Word.old_split
#print axioms Aloha.Reference.Word.local_table

#print axioms Aloha.Window.estimate
#print axioms Aloha.Poisson.tri_total
#print axioms Aloha.Poisson.cloud_pairs

#print axioms Aloha.Certificate.schedule
#print axioms Aloha.Reference.Word.by_schedule
#print axioms Aloha.Reference.Word.certified_window

#print axioms Aloha.Tape.Represents.pair_balance
#print axioms Aloha.Tape.Represents.local
#print axioms Aloha.Tape.Represents.debits
#print axioms Aloha.Time.partner_sum
#print axioms Aloha.Time.UU.gross
#print axioms Aloha.Time.actual_entry
#print axioms Aloha.Time.actual_funding

#print axioms Aloha.Time.time_funding

#print axioms Aloha.Tape.Represents.asset_balance
#print axioms Aloha.Tape.Represents.asset_end
#print axioms Aloha.Tape.Represents.survivors_paid
#print axioms Aloha.Tape.Matches.second_charge

#print axioms Aloha.Frame.first_charge

#print axioms Aloha.Frame.sizes
#print axioms Aloha.Frame.cap_origin
#print axioms Aloha.Frame.full_rows

#print axioms Aloha.Frame.path_funding
#print axioms Aloha.Tape.exchange
#print axioms Aloha.Tape.Represents.refund_integral
#print axioms Aloha.Tape.Represents.cross_integral
#print axioms Aloha.Tape.Observation.caps
#print axioms Aloha.Tape.null_caps
#print axioms Aloha.Tape.Represents.scored_integral

#print axioms Aloha.Frame.step_bound
#print axioms Aloha.Tape.Represents.compensated_integral
#print axioms Aloha.Tape.view_balance
#print axioms Aloha.Tape.Prefix.one_step
#print axioms Aloha.Reference.Tree.total_le
#print axioms Aloha.Reference.Tree.root_flow
#print axioms Aloha.Reference.Tree.path_bound
#print axioms Aloha.Reference.Tree.by_population
#print axioms Aloha.Reference.finite_estimate
#print axioms Aloha.Reference.Policy.survival_eq
#print axioms Aloha.Reference.JointQueries.survival
#print axioms Aloha.Reference.interval_mixed_by_schedule

#check Aloha.Reference.clearing_bound
#check Aloha.Reference.randomized_bound
#check Aloha.Reference.interval_bound
#check Aloha.Reference.interval_randomized
#check Aloha.Reference.interval_average
#check Aloha.Reference.interval_rate
#print axioms Aloha.Reference.clearing_bound
#print axioms Aloha.Reference.randomized_bound
#print axioms Aloha.Reference.interval_bound
#print axioms Aloha.Reference.interval_randomized
#print axioms Aloha.Reference.interval_average
#print axioms Aloha.Reference.interval_rate

/- Check the advertised statement with the intensity and averaged
tails spelled out. This also fails if an extra assumption is added. -/
open Aloha.Reference MeasureTheory in
example {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (A : ℝ) (ha : 0 ≤ A) (plan : Ω → Policy ℝ)
    (m : ∀ h, MeasurableSet {z : Ω × ℝ | z.2 ∈ (plan z.1).query h})
    (p : Summable (fun n => ∫ s, (plan s).survival (volume.restrict (Set.Icc 0 A)) n ∂ν)) :
    40 * A ≤ 21 * ∑' n, ∫ s, (plan s).survival (volume.restrict (Set.Icc 0 A)) n ∂ν :=
  interval_average ν A ha plan m p

/- Exact public statements for marking, arbitrary stopping, rate
and stability. In particular no certificate, path lemma or transfer
principle may be supplied by a caller. -/
section
open Aloha.Reference MeasureTheory Filter
open scoped ENNReal Topology

variable {X U Ω : Type} [MeasurableSpace X] [MeasurableSpace U] [MeasurableSpace Ω]
    (μ : Measure X) [IsFiniteMeasure μ] (ρ : Measure U) [IsProbabilityMeasure ρ]
    (ν : Measure Ω) [IsProbabilityMeasure ν]

example (A : ℝ) (q : Ω → Policy (ℝ × U))
    (m : ∀ h, MeasurableSet {z : Ω × ℝ × U | z.2 ∈ (q z.1).query h}) :
    40 * ENNReal.ofReal A ≤
      21 * mixedTime ((volume.restrict (Set.Icc 0 A)).prod ρ) ν q :=
  private_interval ρ ν A q m

example (p : Ω → Stopped X)
    (m : ∀ h, MeasurableSet {z : Ω × X | z.2 ∈ (p z.1).plan.query h})
    (s : ∀ h, MeasurableSet {ω | (p ω).halt h}) :
    40 * (∫⁻ z, (Canonical.fixed μ).atHit p z ∂ν.prod (Canonical.vectors μ)) ≤
      21 * (∫⁻ z, (Canonical.fixed μ).hit p z ∂ν.prod (Canonical.vectors μ)) :=
  Canonical.finite_stopping μ ν p ⟨m,s⟩

example (p : Ω → Stopped (ℝ × U))
    (m : ∀ h, MeasurableSet {z : Ω × ℝ × U | z.2 ∈ (p z.1).plan.query h})
    (s : ∀ h, MeasurableSet {ω | (p ω).halt h}) :
    let F := (Canonical.halfLine ρ).source
    40 * (∫⁻ z, F.atHit p z ∂ν.prod (Canonical.stream ρ)) ≤
      21 * (∫⁻ z, F.hit p z ∂ν.prod (Canonical.stream ρ)) :=
  Canonical.line_stopping ρ ν p ⟨m,s⟩

example :
    (⨆ q : {q : Ω → Policy (ℝ × U) // JointQueries q},
      limsup (fun a : ℝ => ENNReal.ofReal a / (Canonical.halfLine ρ).tau ν q.val a) atTop) ≤
        (21 / 40 : ℝ≥0∞) := Canonical.rate ρ ν

example : Canonical.fullRate ≤ (21 / 40 : ℝ≥0∞) := Canonical.full_rate

example (p : Ω → Stopped (ℝ × U)) (m : Stopped.Joint p) {r : ℝ} (l : 0 ≤ r)
    (c : ∀ ω h, (p ω).plan.query h ⊆ Prod.fst ⁻¹' Set.Icc 0 (r*(h.length+1)))
    (s : ∀ ε : ℝ, 0 < ε → Tendsto (fun t : ℕ =>
      (ν.prod (Canonical.stream ρ)).real
        {z | ε*t < (Canonical.halfLine ρ).arrivals r t z -
          (Canonical.halfLine ρ).source.output p t z}) atTop (𝓝 0)) :
    r ≤ 21 / 40 := Canonical.stable ρ ν m l c s

example (g : Adaptive Ω ℝ) {r : ℝ} (l : 0 ≤ r)
    (s : (Canonical.halfLine coins).smallInProbability ν (g.online r) r) :
    r ≤ 21 / 40 := Canonical.online ν g l s
end

#print axioms Aloha.Reference.two_stage_bound
#print axioms Aloha.Reference.marked_survival
#print axioms Aloha.Reference.completed_interval
#print axioms Aloha.Reference.completed_base
#print axioms Aloha.Reference.completed_product
#print axioms Aloha.Reference.fresh
#print axioms Aloha.Reference.Adaptive.transmission
#print axioms Aloha.Reference.Adaptive.next_attempts
#print axioms Aloha.Reference.Adaptive.online_attempts
#print axioms Aloha.Reference.Adaptive.persistent_query
#print axioms Aloha.Reference.Adaptive.persistent_bound
#print axioms Aloha.Reference.Stopped.finite_bound
#print axioms Aloha.Reference.Stopped.integrable_stop
#print axioms Aloha.Reference.Source.stopped_exact
#print axioms Aloha.Reference.Source.integrable_exact
#print axioms Aloha.Reference.Source.target_bound
#print axioms Aloha.Reference.Canonical.law
#print axioms Aloha.Reference.Canonical.halfLine
#print axioms Aloha.Reference.Canonical.mixed_identity
#print axioms Aloha.Reference.Canonical.two_stage_mean
#print axioms Aloha.Reference.Canonical.finite_stopping
#print axioms Aloha.Reference.Canonical.line_stopping
#print axioms Aloha.Reference.Canonical.full_rate
#print axioms Aloha.Reference.Canonical.capacity_decimal
#print axioms Aloha.Reference.Canonical.stable
#print axioms Aloha.Reference.Canonical.online
#print axioms Aloha.Reference.HalfLine.shortfall
#print axioms Aloha.Reference.HalfLine.stable_mean
#print axioms Aloha.Reference.HalfLine.loss_rate
#print axioms Aloha.Reference.HalfLine.stable_probability

#check Aloha.Reference.Adaptive.next_attempts
#check Aloha.Reference.Canonical.finite_stopping
#check Aloha.Reference.Canonical.line_stopping
#check Aloha.Reference.Canonical.full_rate
#check Aloha.Reference.Canonical.stable
#check Aloha.Reference.HalfLine.loss_rate

/- Each result must independently reach the exact numbers and
the analytic proof. Include private helpers in the graph traversal. -/
open Lean in
run_cmd do
  let env ← getEnv
  let finite := [`Aloha.Reference.FiniteEstimate.deterministic,
    `Aloha.Reference.JointQueries.survival]
  let stop := [`Aloha.Access.Script.rough, `Aloha.Access.Block.reroute,
    `Aloha.Access.Block.amplify, `Aloha.Reference.Stopped.finite_bound]
  let path := stop ++ [`Aloha.Reference.Source.bounded_stop,
    `Aloha.Reference.Canonical.law]
  let line := path ++ [`Aloha.Reference.Canonical.before_law]
  let causal := line ++ [`Aloha.Reference.HalfLine.causal_run,
    `Aloha.Reference.HalfLine.uniform_tail, `Aloha.Reference.HalfLine.stable_mean]
  -- Cache only the complete closures of shared proof terms.
  -- No cached term is used unless the new root actually reaches it.
  let shared := [`Aloha.Certificate.schedule, `Aloha.Reference.finite_estimate,
    `Aloha.Reference.independent_bound, `Aloha.Reference.Stopped.finite_bound,
    `Aloha.Reference.Source.bounded_stop, `Aloha.Reference.Source.stopped,
    `Aloha.Reference.Canonical.halfLine, `Aloha.Reference.HalfLine.stable_probability]
  let mut closed : NameMap NameSet := {}
  for (root, extra) in (shared.map (fun n => (n, []))) ++ [
      (`Aloha.Reference.interval_rate, finite),
      (`Aloha.Reference.two_stage_bound, finite ++ [`Aloha.Poisson.marked_level]),
      (`Aloha.Reference.Canonical.finite_stopping, path ++ [`Aloha.Reference.Source.stopped_exact]),
      (`Aloha.Reference.Canonical.line_stopping, line ++ [`Aloha.Reference.Source.stopped_exact]),
      (`Aloha.Reference.Canonical.full_rate, line ++ [`Aloha.Reference.Policy.covered]),
      (`Aloha.Reference.Canonical.stable, causal),
      (`Aloha.Reference.Canonical.online, causal),
      (`Aloha.Reference.Adaptive.persistent_bound, stop ++ [`Aloha.Reference.HalfLine.stable_probability]),
      (`Aloha.Reference.HalfLine.loss_rate, stop ++ [`Aloha.Reference.HalfLine.delivered_by])] do
    let mut seen : NameSet := {}
    let mut queue := [root]
    while !queue.isEmpty do
      let n := queue.head!
      queue := queue.tail
      if seen.contains n then continue
      if let some deps := closed.find? n then
        seen := seen.append deps
        continue
      seen := seen.insert n
      let some ci := env.find? n | throwError "Unknown declaration {n}"
      for d in ci.getUsedConstantsAsSet do
        if (`Aloha).isPrefixOf d || d.isInternal || isPrivateName d then
          if let some idx := env.getModuleIdxFor? d then
            let mod := env.header.moduleNames[idx.toNat]!
            unless (`Mathlib).isPrefixOf mod || (`Lean).isPrefixOf mod ||
                (`Init).isPrefixOf mod || (`Std).isPrefixOf mod do
              queue := d :: queue
    if shared.contains root then
      closed := closed.insert root seen
      continue
    for n in [`Aloha.Certificate.full, `Aloha.Numeric.checked, `Aloha.Tests.allPanels,
        `Aloha.TestProof.panel, `Aloha.Certificate.valid, `Aloha.Tail.small, `Aloha.Tail.large,
        `Aloha.Certificate.schedule,
        `Aloha.Frame.path_funding, `Aloha.Tape.exchange, `Aloha.Frame.step_bound,
        `Aloha.Tape.Represents.scored_integral, `Aloha.Reference.Tree.path_bound,
        `Aloha.Reference.Tree.by_population, `Aloha.Reference.finite_estimate] ++ extra do
      unless seen.contains n do throwError "Missing dependency {n} in {root}"
      logInfo m!"{root} uses {n}"
    for (base, count) in [("Aloha.Numeric.valid", 110), ("Aloha.Tests.panel", 109)] do
      for i in [0:count] do
        let num := if i < 10 then "00" ++ toString i else
          if i < 100 then "0" ++ toString i else toString i
        let n := (base ++ num).toName
        unless seen.contains n do throwError "Missing check {n} in {root}"
      logInfo m!"{root} uses all {count} checks {base}*"
