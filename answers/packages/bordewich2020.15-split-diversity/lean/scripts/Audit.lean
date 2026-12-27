module
public meta import Lean.Elab.Command
import all SplitDiversity.Component
import all SplitDiversity.Defs
import all SplitDiversity.Edges
import all SplitDiversity.Exact
import all SplitDiversity.Exchange
import all SplitDiversity.Interpolation
import all SplitDiversity.Link
import all SplitDiversity.Pattern
import all SplitDiversity.Prices
import all SplitDiversity.Prizes
import all SplitDiversity.Quartet
import all SplitDiversity.Results
import all SplitDiversity.Rotation
import all SplitDiversity.Scan
import all SplitDiversity.Stars
import all SplitDiversity.Transfer
import all SplitDiversity.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`SplitDiversity.Component, `SplitDiversity.Defs, `SplitDiversity.Edges, `SplitDiversity.Exact, `SplitDiversity.Exchange, `SplitDiversity.Interpolation, `SplitDiversity.Link, `SplitDiversity.Pattern, `SplitDiversity.Prices, `SplitDiversity.Prizes, `SplitDiversity.Quartet, `SplitDiversity.Results, `SplitDiversity.Rotation, `SplitDiversity.Scan, `SplitDiversity.Stars, `SplitDiversity.Transfer, `SplitDiversity.Solution]
  let required : List Name := [`SplitDiversityChallenge.anchored_hits, `SplitDiversityChallenge.charge_next, `SplitDiversityChallenge.project_skip, `SplitDiversityChallenge.project_take, `SplitDiversityChallenge.opening_at_any_anchor, `SplitDiversityChallenge.two_flip_recognition, `SplitDiversityChallenge.matching_threshold, `SplitDiversityChallenge.witness_branches, `SplitDiversityChallenge.edge_side_characterization, `SplitDiversityChallenge.star_characterization, `SplitDiversityChallenge.exact_cover_reduction, `SplitDiversityChallenge.exchange, `SplitDiversityChallenge.diminishing, `SplitDiversityChallenge.optimal_price, `SplitDiversityChallenge.price_interpolation]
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
