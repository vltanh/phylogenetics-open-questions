module

public meta import Lean.Elab.Command
import all EstimatedGenes.Defs
import all EstimatedGenes.Clocks
import all EstimatedGenes.SmallBall
import all EstimatedGenes.Laplace
import all EstimatedGenes.Constants
import all EstimatedGenes.Main
import all EstimatedGenes.Solution

open Lean Elab Command

elab "#audit_estimated_genes" : command => do
  let env ← getEnv
  let permitted : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked := 0
  for m in env.header.moduleNames, d in env.header.moduleData do
    if (`EstimatedGenes).isPrefixOf m && m != `EstimatedGenes.Challenge then
      for c in d.constNames do
        let axs ← liftCoreM <| collectAxioms c
        unless axs.all (permitted.contains ·) do
          throwError m!"Nonstandard axiom dependency in {c}: {axs}"
        checked := checked + 1
  logInfo m!"Checked {checked} project declarations; only standard Lean axioms used."
  logInfo "Analytic interfaces are theorem hypotheses; read THEOREM-MAP.md before interpreting scope."

#audit_estimated_genes
