import CompressedDCT.Defs
import CompressedDCT.Core
import CompressedDCT.Topology
import CompressedDCT.GapPaths
import CompressedDCT.Runs
import CompressedDCT.SourceBridge
import CompressedDCT.Assembly
import CompressedDCT.Validity
import CompressedDCT.Suffix

open Lean Elab Command

elab "#auditCompressedDCT" : command => do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for (moduleName, data) in env.header.moduleNames.zip env.header.moduleData do
    if (`CompressedDCT).isPrefixOf moduleName && moduleName != `CompressedDCT.Challenge then
      for declaration in data.constNames do
        count := count + 1
        let dependencies ← liftCoreM <| collectAxioms declaration
        unless dependencies.all (allowed.contains ·) do
          throwError m!"Unexpected dependencies in {declaration}: {dependencies}"
  logInfo m!"Audited {count} declarations; only the permitted standard dependencies occur."

#auditCompressedDCT
