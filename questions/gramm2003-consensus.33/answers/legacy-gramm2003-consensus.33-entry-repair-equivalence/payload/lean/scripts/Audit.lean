module

public meta import Lean.Elab.Command
public meta import Lean.Util.CollectAxioms
import all EntryRepair.Defs
import all EntryRepair.Equivalence
import all EntryRepair.Graph
import all EntryRepair.Main
import all EntryRepair.Solution

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let permitted : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  for m in env.header.moduleNames, d in env.header.moduleData do
    if (`EntryRepair).isPrefixOf m && m != `EntryRepair.Challenge then
      for c in d.constNames do
        let axioms ← Lean.collectAxioms c
        let unexpected := axioms.filter (fun a => !permitted.contains a)
        unless unexpected.isEmpty do
          throwError "Unexpected axioms in {c}: {unexpected}"
        checked := checked + 1
  if checked == 0 then
    throwError "Audit saw no project declarations"
  logInfo m!"PASS: {checked} library and solution declarations use only Lean's standard axioms."
