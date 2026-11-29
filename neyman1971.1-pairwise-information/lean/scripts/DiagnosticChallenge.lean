import Lean.Elab.Command
import PairwiseInformation.Challenge

set_option pp.all true

#print PairwiseInformation.tripodDerivativeFirst

open Lean Elab Command in
run_cmd do
  let some (.defnInfo d) := (← getEnv).find? ``PairwiseInformation.tripodDerivativeFirst
    | throwError "Missing tripodDerivativeFirst"
  logInfo m!"name={d.name}; levels={d.levelParams}; height={d.hints.getHeightEx}; safety={repr d.safety}; mutual={d.all}"
  logInfo s!"RAW_TYPE: {d.type}\nRAW_VALUE: {d.value}"
