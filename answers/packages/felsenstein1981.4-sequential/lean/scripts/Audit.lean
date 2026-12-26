module
public meta import Lean.Elab.Command
import all SiteFilter.Anytime
import all SiteFilter.Bellman
import all SiteFilter.Counts
import all SiteFilter.Cross
import all SiteFilter.Cuts
import all SiteFilter.DNA
import all SiteFilter.Defs
import all SiteFilter.Fixed
import all SiteFilter.Parsimony
import all SiteFilter.Pattern
import all SiteFilter.Sequential
import all SiteFilter.Variable
import all SiteFilter.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`SiteFilter.Anytime, `SiteFilter.Bellman, `SiteFilter.Counts, `SiteFilter.Cross, `SiteFilter.Cuts, `SiteFilter.DNA, `SiteFilter.Defs, `SiteFilter.Fixed, `SiteFilter.Parsimony, `SiteFilter.Pattern, `SiteFilter.Sequential, `SiteFilter.Variable, `SiteFilter.Solution]
  let required : List Name := [`SiteFilterChallenge.minimum, `SiteFilterChallenge.contrast, `SiteFilterChallenge.patternMass, `SiteFilterChallenge.bound_le_quarter, `SiteFilterChallenge.singleton_wrong_le_bound, `SiteFilterChallenge.compatible_wrong_pairs, `SiteFilterChallenge.cut_classification, `SiteFilterChallenge.conditional_wrong_le, `SiteFilterChallenge.boundary_wrong_mass, `SiteFilterChallenge.site_wrong_le, `SiteFilterChallenge.components, `SiteFilterChallenge.third, `SiteFilterChallenge.rate_le, `SiteFilterChallenge.active, `SiteFilterChallenge.selected, `SiteFilterChallenge.attain, `SiteFilterChallenge.uniform, `SiteFilterChallenge.allDNA, `SiteFilterChallenge.varyingDNA, `SiteFilterChallenge.dnaBoundary, `SiteFilterChallenge.support, `SiteFilterChallenge.onlyFirst, `SiteFilterChallenge.rangeCross, `SiteFilterChallenge.monotoneCross, `SiteFilterChallenge.safe, `SiteFilterChallenge.sharp, `SiteFilterChallenge.binaryWitness, `SiteFilterChallenge.simultaneous, `SiteFilterChallenge.singleLook, `SiteFilterChallenge.fiveSites, `SiteFilterChallenge.reweight, `SiteFilterChallenge.upperPolicy, `SiteFilterChallenge.optimalPolicy, `SiteFilterChallenge.envelope, `SiteFilterChallenge.anytime]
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
