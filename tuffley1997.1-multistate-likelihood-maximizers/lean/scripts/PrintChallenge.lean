module
public meta import Lean.Elab.Command
import all MultistateLikelihood.Challenge

open Lean Elab Command

elab "#minimum_blocks_metadata" : command => do
  let some (.defnInfo info) := (← getEnv).find? ``MultistateLikelihood.minimumBlocks
    | throwError "minimumBlocks definition missing"
  logInfo m!"minimumBlocks universe parameters: {info.levelParams}; reducibility height: {info.hints.getHeightEx.toNat}"

#minimum_blocks_metadata
set_option pp.all true in
#print MultistateLikelihood.minimumBlocks
