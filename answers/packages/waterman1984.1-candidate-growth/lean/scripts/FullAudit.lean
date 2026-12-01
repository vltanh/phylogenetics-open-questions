import WatermanCandidates.Main
import WatermanCandidates.Counting
import WatermanCandidates.Example
import WatermanCandidates.Homopolymers
import WatermanCandidates.Solution
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  for (m,d) in env.header.moduleNames.zip env.header.moduleData do
    if (`WatermanCandidates).isPrefixOf m && m != `WatermanCandidates.Challenge then
      for c in d.constNames do
        let axioms ← Lean.collectAxioms c
        for ax in axioms do
          unless ax ∈ allowed do throwError "{c} depends on {ax}"
        checked := checked+1
  unless checked > 0 do throwError "No project declarations found"
  logInfo m!"Audited {checked} project declarations, including private and generated declarations."
