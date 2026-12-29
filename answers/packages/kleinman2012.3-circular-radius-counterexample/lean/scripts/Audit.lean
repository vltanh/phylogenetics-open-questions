module

public meta import Lean.Elab.Command
import all CircularRadius.Certificates
import all CircularRadius.Data
import all CircularRadius.Defs
import all CircularRadius.Finite.Certificate00
import all CircularRadius.Finite.Certificate01
import all CircularRadius.Finite.Certificate02
import all CircularRadius.Finite.Certificate03
import all CircularRadius.Finite.Certificate04
import all CircularRadius.Finite.Certificate05
import all CircularRadius.Finite.Certificate06
import all CircularRadius.Finite.Certificate07
import all CircularRadius.Finite.Certificate08
import all CircularRadius.Finite.Certificate09
import all CircularRadius.Finite.Certificate10
import all CircularRadius.Finite.Certificate11
import all CircularRadius.Finite.Certificate12
import all CircularRadius.Finite.Certificate13
import all CircularRadius.Finite.Certificate14
import all CircularRadius.Finite.Certificate15
import all CircularRadius.Finite.Certificate16
import all CircularRadius.Finite.Certificate17
import all CircularRadius.Finite.Certificate18
import all CircularRadius.Finite.Certificate19
import all CircularRadius.Finite.Certificate20
import all CircularRadius.Finite.Certificate21
import all CircularRadius.Finite.Certificate22
import all CircularRadius.Finite.Circularity00
import all CircularRadius.Finite.Circularity01
import all CircularRadius.Finite.Circularity02
import all CircularRadius.Finite.Circularity03
import all CircularRadius.Finite.Circularity04
import all CircularRadius.Finite.Circularity05
import all CircularRadius.Finite.Circularity06
import all CircularRadius.Finite.Circularity07
import all CircularRadius.Finite.Circularity08
import all CircularRadius.Finite.Circularity09
import all CircularRadius.Finite.Coefficient00
import all CircularRadius.Finite.Coefficient01
import all CircularRadius.Finite.Coefficient02
import all CircularRadius.Finite.Coefficient03
import all CircularRadius.Finite.Coefficient04
import all CircularRadius.Finite.Coefficient05
import all CircularRadius.Finite.Coefficient06
import all CircularRadius.Finite.Coefficient07
import all CircularRadius.Finite.Coefficient08
import all CircularRadius.Finite.Coefficient09
import all CircularRadius.Finite.Radius00
import all CircularRadius.Finite.Radius01
import all CircularRadius.Finite.Radius02
import all CircularRadius.Finite.Radius03
import all CircularRadius.Finite.Radius04
import all CircularRadius.Finite.Radius05
import all CircularRadius.Finite.Radius06
import all CircularRadius.Finite.Radius07
import all CircularRadius.Finite.Radius08
import all CircularRadius.Finite.Radius09
import all CircularRadius.Finite.Radius10
import all CircularRadius.Finite.Radius11
import all CircularRadius.Finite.Radius12
import all CircularRadius.Finite.Radius13
import all CircularRadius.Finite.Radius14
import all CircularRadius.Finite.Radius15
import all CircularRadius.Finite.Radius16
import all CircularRadius.Finite.Radius17
import all CircularRadius.Finite.Radius18
import all CircularRadius.Finite.Radius19
import all CircularRadius.Finite.Radius20
import all CircularRadius.Finite.Radius21
import all CircularRadius.Finite.Radius22
import all CircularRadius.Finite.Radius23
import all CircularRadius.Finite.Radius24
import all CircularRadius.Finite.Radius25
import all CircularRadius.Finite.Radius26
import all CircularRadius.Finite.Radius27
import all CircularRadius.Finite.Radius28
import all CircularRadius.Finite.Radius29
import all CircularRadius.Finite.Star0
import all CircularRadius.Finite.Star1
import all CircularRadius.Finite.Star2
import all CircularRadius.Finite.Star3
import all CircularRadius.Finite.Star4
import all CircularRadius.Finite.SymmetryData
import all CircularRadius.Finite.Tours
import all CircularRadius.Main
import all CircularRadius.Robustness
import all CircularRadius.Solution

#print axioms CircularRadiusChallenge.pair_radius_iff
#print axioms CircularRadiusChallenge.linear_radius_iff_ratios
#print axioms CircularRadiusChallenge.normalized_length
#print axioms CircularRadiusChallenge.canonical_exact_third_radius
#print axioms CircularRadiusChallenge.midpoint_error_bounds
#print axioms CircularRadiusChallenge.midpoint_scores
#print axioms CircularRadiusChallenge.no_reconstruction_above_third
#print axioms CircularRadiusChallenge.circular_radius_counterexample

open Lean Elab Command

elab "#auditCircularRadius" : command => do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for (moduleName, data) in env.header.moduleNames.zip env.header.moduleData do
    if (`CircularRadius).isPrefixOf moduleName && moduleName != `CircularRadius.Challenge then
      for declaration in data.constNames do
        count := count + 1
        let dependencies ← liftCoreM <| collectAxioms declaration
        unless dependencies.all (allowed.contains ·) do
          throwError m!"Unexpected dependencies in {declaration}: {dependencies}"
  logInfo m!"Audited {count} declarations; only the permitted standard dependencies occur."

#auditCircularRadius
