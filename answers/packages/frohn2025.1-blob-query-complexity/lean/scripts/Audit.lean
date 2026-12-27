module

public meta import Lean.Elab.Command
import all BlobQueries.Defs
import all BlobQueries.Tournament
import all BlobQueries.Search
import all BlobQueries.Compression
import all BlobQueries.Amortization
import all BlobQueries.Linear
import all BlobQueries.Main
import all BlobQueries.CountedDefs
import all BlobQueries.Counted
import all BlobQueries.CappedDefs
import all BlobQueries.Capped
import all BlobQueries.ExpansionDefs
import all BlobQueries.Expansion
import all BlobQueries.TraceReplay
import all BlobQueries.CFDefs
import all BlobQueries.CFDecoder
import all BlobQueries.WeightedReplay
import all BlobQueries.Concentration
import all BlobQueries.StatisticalReconstruction
import all BlobQueries.Solution

/-! Check every project constant, with proof bodies exposed, against the standard axiom allowlist.
The Challenge is deliberately excluded: it contains the designated statement placeholders. -/

open Lean Elab Command

namespace Audit

meta def allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def reported : List Name :=
  [``BlobQueries.tournament_certificate,
   ``BlobQueries.linear_search,
   ``BlobQueries.quadratic_reconstruction_budget,
   ``BlobQueries.counted_linear_search,
   ``BlobQueries.concrete_reconstruction_budget,
   ``BlobQueries.evalOracle_replay,
   ``BlobQueries.thresholdCF_quarter_margin,
   ``BlobQueries.cf_program_replay,
   ``BlobQueries.oracle_failure_mass_le_product,
   ``BlobQueries.cf_reconstruction_quadratic_failure_bound,
   ``BlobQueries.cf_capped_reconstruction_bound]

elab "#audit" : command => do
  let env ← getEnv
  let mut names : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if (`BlobQueries).isPrefixOf m && m != `BlobQueries.Challenge then
      for n in d.constNames do
        names := names.insert n
  let mut bad : Array Name := #[]
  for n in names do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!allowed.contains ·) then
      bad := bad.push n
  for n in reported do
    let axs ← liftCoreM <| collectAxioms n
    logInfo m!"{n}: {axs}"
  unless bad.isEmpty do
    throwError m!"Nonstandard axioms in project declarations: {bad}"
  logInfo m!"Checked {names.size} project declarations: only propext, Classical.choice and Quot.sound."

end Audit

#audit
