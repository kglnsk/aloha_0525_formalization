import Analytic
import Lean

/-! Reject any nonstandard axiom attached to a declaration in the
project namespace, including auxiliary declarations and definitions. -/
open Lean in
run_cmd do
  let env ← getEnv
  for name in [`Aloha.Certificate.full,`Aloha.Numeric.nodes,`Aloha.Certificate.witness] do
    if env.contains name then throwError "Numerical table leaked into Analytic through {name}"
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


#print Aloha.Schedule
#print axioms Aloha.Reference.Word.by_schedule
#print axioms Aloha.Reference.Word.local_table
#print axioms Aloha.Time.exchangeFunding
#print axioms Aloha.Reference.FiniteEstimate.randomized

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

#check Aloha.Reference.clearing_by_schedule
#check Aloha.Reference.randomized_by_schedule
#check Aloha.Reference.interval_by_schedule
#check Aloha.Reference.interval_average_by_schedule
#check Aloha.Reference.interval_mixed_by_schedule
#print axioms Aloha.Reference.clearing_by_schedule
#print axioms Aloha.Reference.randomized_by_schedule
#print axioms Aloha.Reference.interval_average_by_schedule
