import Witness.Binding
import VerifiedSchedule

/-! Standalone certificate and data check. No analytical argument
about trees or stopping is imported by this audit. -/
open Aloha

example : Witness.fileRows.map (List.map Witness.value) = Numeric.nodes.map Witness.columns :=
  Witness.exact_table
example : Numeric.nodes.all Numeric.valid = true := Numeric.checked
example : Numeric.gaps.all Tests.passes = true := Tests.allPanels
example : Certificate.Complete Certificate.witness := Certificate.full
example : Nonempty Schedule := Certificate.exists_schedule

open Lean in
run_cmd do
  let env ← getEnv
  if env.contains `Aloha.Reference.finite_estimate then throwError "Analytic proof imported"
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

#print Aloha.Certificate.Complete
#print axioms Aloha.Witness.exact_table
#print axioms Aloha.Numeric.checked
#print axioms Aloha.Tests.allPanels
#print axioms Aloha.TestProof.interior
#print axioms Aloha.TestProof.panel
#print axioms Aloha.Certificate.valid
#print axioms Aloha.Certificate.full
#print axioms Aloha.Certificate.schedule
