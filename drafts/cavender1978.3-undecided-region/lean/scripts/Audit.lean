module
public meta import Lean.Elab.Command
import all QuartetDesign.Defs
import all QuartetDesign.Model
import all QuartetDesign.Calibration
import all QuartetDesign.Design
import all QuartetDesign.Solution

open Lean Elab Command

elab "#audit_quartet_design" : command => do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked := 0
  for m, d in env.header.moduleNames, env.header.moduleData do
    if (`QuartetDesign).isPrefixOf m && m != `QuartetDesign.Challenge then
      for c in d.constNames do
        let axs ← liftCoreM <| collectAxioms c
        if axs.any (!allowed.contains ·) then
          throwError m!"nonstandard axioms in {c}: {axs}"
        checked := checked + 1
  logInfo m!"Checked {checked} library and Solution declarations."

#audit_quartet_design
