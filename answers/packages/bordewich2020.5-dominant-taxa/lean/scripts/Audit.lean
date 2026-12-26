module
public meta import Lean.Elab.Command
import all DominantTaxa.Adaptive
import all DominantTaxa.Barrier
import all DominantTaxa.Block
import all DominantTaxa.Bound
import all DominantTaxa.Bridge
import all DominantTaxa.Carrier
import all DominantTaxa.Color
import all DominantTaxa.Comparison
import all DominantTaxa.Contract
import all DominantTaxa.Cut
import all DominantTaxa.Defs
import all DominantTaxa.Exchange
import all DominantTaxa.Factors
import all DominantTaxa.Gall
import all DominantTaxa.Graft
import all DominantTaxa.Graph
import all DominantTaxa.Greedy
import all DominantTaxa.Hierarchy
import all DominantTaxa.Labels
import all DominantTaxa.Lift
import all DominantTaxa.Marks
import all DominantTaxa.Nested
import all DominantTaxa.Normalize
import all DominantTaxa.Offset
import all DominantTaxa.Outgroups
import all DominantTaxa.Pieces
import all DominantTaxa.Prune
import all DominantTaxa.Rename
import all DominantTaxa.Results
import all DominantTaxa.Spine
import all DominantTaxa.Splice
import all DominantTaxa.Thin
import all DominantTaxa.Three
import all DominantTaxa.Wing
import all DominantTaxa.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`DominantTaxa.Adaptive, `DominantTaxa.Barrier, `DominantTaxa.Block, `DominantTaxa.Bound, `DominantTaxa.Bridge, `DominantTaxa.Carrier, `DominantTaxa.Color, `DominantTaxa.Comparison, `DominantTaxa.Contract, `DominantTaxa.Cut, `DominantTaxa.Defs, `DominantTaxa.Exchange, `DominantTaxa.Factors, `DominantTaxa.Gall, `DominantTaxa.Graft, `DominantTaxa.Graph, `DominantTaxa.Greedy, `DominantTaxa.Hierarchy, `DominantTaxa.Labels, `DominantTaxa.Lift, `DominantTaxa.Marks, `DominantTaxa.Nested, `DominantTaxa.Normalize, `DominantTaxa.Offset, `DominantTaxa.Outgroups, `DominantTaxa.Pieces, `DominantTaxa.Prune, `DominantTaxa.Rename, `DominantTaxa.Results, `DominantTaxa.Spine, `DominantTaxa.Splice, `DominantTaxa.Thin, `DominantTaxa.Three, `DominantTaxa.Wing, `DominantTaxa.Solution]
  let required : List Name := [`DominantTaxaChallenge.factor_iff, `DominantTaxaChallenge.small_obstruction, `DominantTaxaChallenge.unbounded_at_one, `DominantTaxaChallenge.three_taxa, `DominantTaxaChallenge.factor_step, `DominantTaxaChallenge.recursive_obstruction, `DominantTaxaChallenge.greedy_width, `DominantTaxaChallenge.static_width, `DominantTaxaChallenge.irreducible_width, `DominantTaxaChallenge.outgroup_bound]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : NameSet := {}
  for name in required do
    unless env.contains name do
      throwError "Solution declaration missing"
  for m in env.header.moduleNames, d in env.header.moduleData do
    if included.contains m then
      for c in d.constNames do
        unless checked.contains c do
          checked := checked.insert c
          let used ← liftCoreM <| collectAxioms c
          unless used.all allowed.contains do
            throwError m!"{c} uses nonstandard axioms {used}"
  for name in required do
    unless checked.contains name do
      throwError "Solution declaration bypassed the library axiom check"
  logInfo m!"Checked {checked.size} declarations including {required.length} Solution targets"

#verify_pr
