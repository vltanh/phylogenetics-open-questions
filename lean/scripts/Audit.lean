module

public meta import Lean.Elab.Command
import all LogDetRate.Defs
import all LogDetRate.Main
import all LogDetRate.Solution

open Lean Elab Command
/- Fail the command if any declaration defined in the package or its Solution
uses an axiom outside the standard logical foundations, except for the single
open signed-tail estimate and the two probability guarantees which invoke it. -/
run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  for m in env.header.moduleNames, d in env.header.moduleData do
    if (`LogDetRate).isPrefixOf m then
      for c in d.constNames do
        let axioms ← Lean.collectAxioms c
        let recorded := [``LogDetRate.signed_tail, ``LogDetRate.rate_bound, ``LogDetRate.observed_certificate,
          ``LogDetRateChallenge.signed_tail, ``LogDetRateChallenge.rate_bound,
          ``LogDetRateChallenge.observed_certificate]

        for ax in axioms do
          unless ax ∈ allowed || (ax == ``sorryAx && c ∈ recorded) do throwError "{c} depends on {ax}"
        checked := checked + 1
  unless checked > 0 do throwError "No package declarations found"
  logInfo m!"Audited {checked} declarations including the named exceptions for the single signed-tail obligation."
