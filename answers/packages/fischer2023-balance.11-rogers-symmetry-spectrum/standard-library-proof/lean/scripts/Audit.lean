module

public meta import Lean.Elab.Command
public meta import Lean.Util.CollectAxioms
import all IndexSpectra.Bits
import all IndexSpectra.Defs
import all IndexSpectra.Bounds
import all IndexSpectra.Construct
import all IndexSpectra.Main
import all IndexSpectra.Solution

open Lean Elab Command

/- Fail, rather than merely print, if any library or solution declaration depends
on sorryAx, native-decide trust, or an additional axiom. All module-private proof
bodies are imported above, so they participate in the dependency traversal. -/
run_cmd do
  let env ← getEnv
  let permitted : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  for m in env.header.moduleNames, d in env.header.moduleData do
    if (`IndexSpectra).isPrefixOf m && m != `IndexSpectra.Challenge then
      for c in d.constNames do
        let axioms ← Lean.collectAxioms c
        let unexpected := axioms.filter (fun a => !permitted.contains a)
        unless unexpected.isEmpty do
          throwError "Unexpected axioms in {c}: {unexpected}"
        checked := checked + 1
  if checked == 0 then
    throwError "Audit saw no project declarations"
  logInfo m!"PASS: {checked} library and solution declarations use only Lean's standard axioms."
