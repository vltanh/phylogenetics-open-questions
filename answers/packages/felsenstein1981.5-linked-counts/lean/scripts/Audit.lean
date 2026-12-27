module
public meta import Lean.Elab.Command
import all BranchNoise.Counts
import all BranchNoise.Cross
import all BranchNoise.Defs
import all BranchNoise.Divergence
import all BranchNoise.Grid
import all BranchNoise.Product
import all BranchNoise.Root
import all BranchNoise.Shape
import all BranchNoise.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`BranchNoise.Counts, `BranchNoise.Cross, `BranchNoise.Defs, `BranchNoise.Divergence, `BranchNoise.Grid, `BranchNoise.Product, `BranchNoise.Root, `BranchNoise.Shape, `BranchNoise.Solution]
  let required : List Name := [`BranchNoiseChallenge.firstStep, `BranchNoiseChallenge.decreasingRoot, `BranchNoiseChallenge.rootValues, `BranchNoiseChallenge.ancestral, `BranchNoiseChallenge.path, `BranchNoiseChallenge.elapsed, `BranchNoiseChallenge.isolated, `BranchNoiseChallenge.values, `BranchNoiseChallenge.poisson, `BranchNoiseChallenge.scatter, `BranchNoiseChallenge.polar, `BranchNoiseChallenge.shortPoint, `BranchNoiseChallenge.quadrature, `BranchNoiseChallenge.necessary, `BranchNoiseChallenge.split, `BranchNoiseChallenge.spectrum, `BranchNoiseChallenge.difference, `BranchNoiseChallenge.shape, `BranchNoiseChallenge.limitShape, `BranchNoiseChallenge.decrease, `BranchNoiseChallenge.grid, `BranchNoiseChallenge.productDrift, `BranchNoiseChallenge.occupation, `BranchNoiseChallenge.decay, `BranchNoiseChallenge.positive, `BranchNoiseChallenge.strict, `BranchNoiseChallenge.crossover, `BranchNoiseChallenge.degenerate]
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
