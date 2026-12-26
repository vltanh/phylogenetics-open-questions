module
public meta import Lean.Elab.Command
import all BackboneDegree.Assembly
import all BackboneDegree.Base
import all BackboneDegree.Centre
import all BackboneDegree.Compatible
import all BackboneDegree.Completion
import all BackboneDegree.Count
import all BackboneDegree.Criterion
import all BackboneDegree.Defs
import all BackboneDegree.Factors
import all BackboneDegree.Fill
import all BackboneDegree.Forks
import all BackboneDegree.Keys
import all BackboneDegree.Pairs
import all BackboneDegree.Patterns
import all BackboneDegree.Ports
import all BackboneDegree.Potential
import all BackboneDegree.Product
import all BackboneDegree.Reduce
import all BackboneDegree.Restrict
import all BackboneDegree.Results
import all BackboneDegree.Score
import all BackboneDegree.States
import all BackboneDegree.Time
import all BackboneDegree.Trees
import all BackboneDegree.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`BackboneDegree.Assembly, `BackboneDegree.Base, `BackboneDegree.Centre, `BackboneDegree.Compatible, `BackboneDegree.Completion, `BackboneDegree.Count, `BackboneDegree.Criterion, `BackboneDegree.Defs, `BackboneDegree.Factors, `BackboneDegree.Fill, `BackboneDegree.Forks, `BackboneDegree.Keys, `BackboneDegree.Pairs, `BackboneDegree.Patterns, `BackboneDegree.Ports, `BackboneDegree.Potential, `BackboneDegree.Product, `BackboneDegree.Reduce, `BackboneDegree.Restrict, `BackboneDegree.Results, `BackboneDegree.Score, `BackboneDegree.States, `BackboneDegree.Time, `BackboneDegree.Trees, `BackboneDegree.Solution]
  let required : List Name := [`BackboneDegreeChallenge.binary_edge_criterion, `BackboneDegreeChallenge.reject_crossing, `BackboneDegreeChallenge.factor_refinements, `BackboneDegreeChallenge.assemble_witness, `BackboneDegreeChallenge.fans_detect_cut, `BackboneDegreeChallenge.count_forks, `BackboneDegreeChallenge.local_work_bound, `BackboneDegreeChallenge.degree_alphabet_bound, `BackboneDegreeChallenge.compress_columns, `BackboneDegreeChallenge.preserve_topologies, `BackboneDegreeChallenge.remainder_criterion, `BackboneDegreeChallenge.proper_recurrence, `BackboneDegreeChallenge.table_root, `BackboneDegreeChallenge.pair_test, `BackboneDegreeChallenge.residual_vector, `BackboneDegreeChallenge.polynomial_time, `BackboneDegreeChallenge.uniform_time]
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
