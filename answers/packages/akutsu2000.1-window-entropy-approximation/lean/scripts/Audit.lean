module
public meta import Lean.Elab.Command
import all WindowEntropy.Aligned
import all WindowEntropy.Binary
import all WindowEntropy.Charges
import all WindowEntropy.Column
import all WindowEntropy.Defs
import all WindowEntropy.Direction
import all WindowEntropy.Encode
import all WindowEntropy.Game
import all WindowEntropy.Gap
import all WindowEntropy.Overlap
import all WindowEntropy.Parameters
import all WindowEntropy.Periods
import all WindowEntropy.Results
import all WindowEntropy.Scalar
import all WindowEntropy.Test
import all WindowEntropy.Tiles
import all WindowEntropy.Transfer
import all WindowEntropy.Walsh
import all WindowEntropy.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`WindowEntropy.Aligned, `WindowEntropy.Binary, `WindowEntropy.Charges, `WindowEntropy.Column, `WindowEntropy.Defs, `WindowEntropy.Direction, `WindowEntropy.Encode, `WindowEntropy.Game, `WindowEntropy.Gap, `WindowEntropy.Overlap, `WindowEntropy.Parameters, `WindowEntropy.Periods, `WindowEntropy.Results, `WindowEntropy.Scalar, `WindowEntropy.Test, `WindowEntropy.Tiles, `WindowEntropy.Transfer, `WindowEntropy.Walsh, `WindowEntropy.Solution]
  let required : List Name := [`WindowEntropyChallenge.divergence_phi, `WindowEntropyChallenge.scalar_bounds, `WindowEntropyChallenge.kl_bounds, `WindowEntropyChallenge.binary_bounds, `WindowEntropyChallenge.walsh_point, `WindowEntropyChallenge.affine_coefficients, `WindowEntropyChallenge.support_bound, `WindowEntropyChallenge.projected_energy, `WindowEntropyChallenge.orthogonal_row_mass, `WindowEntropyChallenge.directional_decoder, `WindowEntropyChallenge.correlation, `WindowEntropyChallenge.primes_code, `WindowEntropyChallenge.parameters, `WindowEntropyChallenge.power_information, `WindowEntropyChallenge.entropy_gap, `WindowEntropyChallenge.binary_reduction, `WindowEntropyChallenge.threshold_no, `WindowEntropyChallenge.threshold_yes, `WindowEntropyChallenge.information_energy, `WindowEntropyChallenge.binary_energy, `WindowEntropyChallenge.expected_transfer, `WindowEntropyChallenge.machine_transfer, `WindowEntropyChallenge.column_order, `WindowEntropyChallenge.column_ratio]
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
