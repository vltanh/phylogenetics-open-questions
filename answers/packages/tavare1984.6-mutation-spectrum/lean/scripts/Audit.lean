module
public meta import Lean.Elab.Command
import all HitSpectrum.Bounds
import all HitSpectrum.Defs
import all HitSpectrum.Events
import all HitSpectrum.Kernel
import all HitSpectrum.Limits
import all HitSpectrum.Product
import all HitSpectrum.Resolver
import all HitSpectrum.Spectrum
import all HitSpectrum.Variation
import all HitSpectrum.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`HitSpectrum.Bounds, `HitSpectrum.Defs, `HitSpectrum.Events, `HitSpectrum.Kernel, `HitSpectrum.Limits, `HitSpectrum.Product, `HitSpectrum.Resolver, `HitSpectrum.Spectrum, `HitSpectrum.Variation, `HitSpectrum.Solution]
  let required : List Name := [`HitSpectrumChallenge.equation, `HitSpectrumChallenge.unwind, `HitSpectrumChallenge.invertible, `HitSpectrumChallenge.resolver, `HitSpectrumChallenge.admissible, `HitSpectrumChallenge.pgf, `HitSpectrumChallenge.two, `HitSpectrumChallenge.comparison, `HitSpectrumChallenge.nonsingular, `HitSpectrumChallenge.branch, `HitSpectrumChallenge.mass, `HitSpectrumChallenge.disjointCounts, `HitSpectrumChallenge.difference, `HitSpectrumChallenge.equality, `HitSpectrumChallenge.poissonLoss, `HitSpectrumChallenge.psiDeriv, `HitSpectrumChallenge.upper, `HitSpectrumChallenge.remainder, `HitSpectrumChallenge.lower, `HitSpectrumChallenge.productLaw, `HitSpectrumChallenge.squeeze, `HitSpectrumChallenge.expDiff, `HitSpectrumChallenge.cubic, `HitSpectrumChallenge.oneSite, `HitSpectrumChallenge.triples, `HitSpectrumChallenge.tail, `HitSpectrumChallenge.eventBound, `HitSpectrumChallenge.exceptional, `HitSpectrumChallenge.moment, `HitSpectrumChallenge.variation, `HitSpectrumChallenge.telescoping, `HitSpectrumChallenge.moments, `HitSpectrumChallenge.critical, `HitSpectrumChallenge.supercritical]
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
