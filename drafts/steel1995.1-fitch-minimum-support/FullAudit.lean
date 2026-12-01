import FitchSupport
import Lean

open Lean Elab Command

-- These original v4.19 files use ordinary imports, which expose proof bodies.
-- Every project declaration is in FitchSupport, including the generated
-- private declarations under _private.FitchSupport.<module>.
elab "#audit_fitch_library" : command => do
  let env ← getEnv
  let standard := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count := 0
  let mut bad : Array Name := #[]
  let mut compilerStages : Array Name := #[]
  for (name, info) in env.constants.toList do
    if (`FitchSupport).isPrefixOf name || name.toString.startsWith "_private.FitchSupport" then
      -- Lean 4.19 emits unsafe _cstage runtime implementations containing
      -- erased proof placeholders (lcProof). They cannot be used in proofs.
      -- Reject every other unsafe project declaration; never allow lcProof
      -- or any other extra axiom in the logical library.
      if info.isUnsafe then
        if (name.toString.splitOn "._cstage").length == 2 then
          compilerStages := compilerStages.push name
        else
          bad := bad.push name
        continue
      count := count + 1
      let axs ← liftCoreM <| collectAxioms name
      if axs.any (!standard.contains ·) then
        bad := bad.push name
  unless bad.isEmpty do
    throwError m!"Nonstandard axioms in project declarations: {bad}"
  logInfo m!"Checked {count} public, private and generated project declarations: standard axioms only."
  logInfo m!"Excluded {compilerStages.size} unsafe compiler runtime stages (_cstage), which cannot occur in logical proofs."

#audit_fitch_library
