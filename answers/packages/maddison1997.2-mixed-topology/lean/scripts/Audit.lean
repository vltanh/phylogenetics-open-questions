module
public meta import Lean.Elab.Command
public meta import Lean.Util.CollectAxioms
import all MixedTopology
import all MixedTopology.Defs
import all MixedTopology.Identify
import all MixedTopology.Limit
import all MixedTopology.Posterior
import all MixedTopology.Pulse
import all MixedTopology.Quartet
import all MixedTopology.QuartetDefs
import all MixedTopology.Rates
import all MixedTopology.Risk
import all MixedTopology.RiskDefs
import all MixedTopology.Sampling
import all MixedTopology.Stability
import all MixedTopology.Solution

open Lean Elab Command

meta def usedConstants (env : Environment) (c : Name) : Array Name :=
  match env.find? c with
  | some (.thmInfo t) => t.type.getUsedConstants ++ t.value.getUsedConstants
  | some (.defnInfo d) => d.type.getUsedConstants ++ d.value.getUsedConstants
  | some (.opaqueInfo o) => o.type.getUsedConstants ++ o.value.getUsedConstants
  | some (.inductInfo i) => i.type.getUsedConstants ++ i.ctors.toArray
  | some ci => ci.type.getUsedConstants
  | none => #[]

meta def resultUses (env : Environment) (library results : NameSet) (root : Name) :
    Array Name := Id.run do
  let mut visited : NameSet := {}
  let mut stack : List Name := (usedConstants env root).toList
  let mut found : Array Name := #[]
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c || c == root then continue
      visited := visited.insert c
      if results.contains c then
        found := found.push c
        continue
      if !library.contains c then continue
      for d in usedConstants env c do
        if !visited.contains d then stack := d :: stack
  return found

meta def paperResults : List (String × Name) :=
  [("prop:law", ``MixedTopology.Proof.race),
   ("prop:law", ``MixedTopology.Proof.restricted_pair),
   ("prop:law", ``MixedTopology.Proof.pass_law),
   ("prop:law", ``MixedTopology.Proof.push_law),
   ("prop:law", ``MixedTopology.Proof.mix_law),
   ("prop:law", ``MixedTopology.Proof.pair_normalization),
   ("lem:profile", ``MixedTopology.Proof.duplicate_signal),
   ("lem:profile", ``MixedTopology.Proof.three_way),
   ("lem:profile", ``MixedTopology.Proof.amplitude_positive),
   ("lem:profile", ``MixedTopology.Proof.orientation),
   ("lem:rates", ``MixedTopology.Proof.count_ineq),
   ("lem:rates", ``MixedTopology.Proof.pulse_mass),
   ("lem:rates", ``MixedTopology.Proof.dominance),
   ("lem:rates", ``MixedTopology.Proof.pulse_step),
   ("thm:pulse", ``MixedTopology.Proof.off_bound),
   ("thm:pulse", ``MixedTopology.Proof.peak),
   ("thm:pulse", ``MixedTopology.Proof.pulse_ne),
   ("thm:pulse", ``MixedTopology.Proof.pulse_injective),
   ("thm:pulse", ``MixedTopology.Proof.recover_rate),
   ("thm:pulse", ``MixedTopology.Proof.panel_injective),
   ("thm:pulse", ``MixedTopology.Proof.consecutive),
   ("prop:stability", ``MixedTopology.Proof.pulse_gap),
   ("prop:stability", ``MixedTopology.Proof.panel_gap),
   ("thm:identification", ``MixedTopology.Proof.ratio),
   ("thm:identification", ``MixedTopology.Proof.parameters),
   ("thm:identification", ``MixedTopology.Proof.recover_topology),
   ("thm:identification", ``MixedTopology.Proof.profile_ne),
   ("thm:identification", ``MixedTopology.Proof.mixed_inference),
   ("prop:quartet", ``MixedTopology.Proof.unmix),
   ("prop:quartet", ``MixedTopology.Proof.crossed_id),
   ("prop:quartet", ``MixedTopology.Proof.crossed_strict),
   ("prop:quartet", ``MixedTopology.Proof.quartet),
   ("prop:limit", ``MixedTopology.Proof.pulse_repeat),
   ("prop:limit", ``MixedTopology.Proof.confounding),
   ("prop:limit", ``MixedTopology.Proof.span_one),
   ("prop:limit", ``MixedTopology.Proof.equal_panels),
   ("prop:posterior", ``MixedTopology.Proof.iid_total),
   ("prop:posterior", ``MixedTopology.Proof.iid_law),
   ("prop:posterior", ``MixedTopology.Proof.posterior_law),
   ("prop:posterior", ``MixedTopology.Proof.posterior_balance),
   ("prop:posterior", ``MixedTopology.Proof.posterior_best),
   ("thm:risk", ``MixedTopology.Proof.strict_affinity),
   ("thm:risk", ``MixedTopology.Proof.affinity_pow),
   ("thm:risk", ``MixedTopology.Proof.risk_bound),
   ("thm:risk", ``MixedTopology.Proof.risk_limit)]

elab "#verify_mix" : command => do
  let env ← getEnv
  let included : List Name := [`MixedTopology,
    `MixedTopology.Defs,
    `MixedTopology.Identify,
    `MixedTopology.Limit,
    `MixedTopology.Posterior,
    `MixedTopology.Pulse,
    `MixedTopology.Quartet,
    `MixedTopology.QuartetDefs,
    `MixedTopology.Rates,
    `MixedTopology.Risk,
    `MixedTopology.RiskDefs,
    `MixedTopology.Sampling,
    `MixedTopology.Stability,
    `MixedTopology.Solution]
  let required : List Name := [`MixedTopology.race,
    `MixedTopology.restricted_pair,
    `MixedTopology.pass_law,
    `MixedTopology.push_law,
    `MixedTopology.mix_law,
    `MixedTopology.pair_normalization,
    `MixedTopology.duplicate_signal,
    `MixedTopology.three_way,
    `MixedTopology.amplitude_positive,
    `MixedTopology.orientation,
    `MixedTopology.count_ineq,
    `MixedTopology.pulse_mass,
    `MixedTopology.dominance,
    `MixedTopology.pulse_step,
    `MixedTopology.off_bound,
    `MixedTopology.peak,
    `MixedTopology.pulse_ne,
    `MixedTopology.pulse_injective,
    `MixedTopology.recover_rate,
    `MixedTopology.panel_injective,
    `MixedTopology.consecutive,
    `MixedTopology.pulse_gap,
    `MixedTopology.panel_gap,
    `MixedTopology.ratio,
    `MixedTopology.parameters,
    `MixedTopology.recover_topology,
    `MixedTopology.profile_ne,
    `MixedTopology.mixed_inference,
    `MixedTopology.unmix,
    `MixedTopology.crossed_id,
    `MixedTopology.crossed_strict,
    `MixedTopology.quartet,
    `MixedTopology.pulse_repeat,
    `MixedTopology.confounding,
    `MixedTopology.span_one,
    `MixedTopology.equal_panels,
    `MixedTopology.iid_total,
    `MixedTopology.iid_law,
    `MixedTopology.posterior_law,
    `MixedTopology.posterior_balance,
    `MixedTopology.posterior_best,
    `MixedTopology.strict_affinity,
    `MixedTopology.affinity_pow,
    `MixedTopology.risk_bound,
    `MixedTopology.risk_limit]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : NameSet := {}
  let mut seenModules : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if included.contains m then
      seenModules := seenModules.insert m
      for c in d.constNames do
        unless checked.contains c do
          checked := checked.insert c
          let used ← liftCoreM <| collectAxioms c
          unless used.all allowed.contains do
            throwError m!"{c} uses nonstandard axioms {used}"
  for mod in included do
    unless seenModules.contains mod do
      throwError m!"Missing library or solution module {mod}"
  for name in required do
    unless checked.contains name do
      throwError m!"Missing Solution declaration {name}"
  let targets : NameSet := paperResults.foldl (fun s p => s.insert p.2) {}
  let mut rows : Array String := #[]
  for (label, n) in paperResults do
    unless checked.contains n do throwError m!"Missing proof declaration {n}"
    let uses := resultUses env checked targets n
    rows := rows.push (s!"{label}\t{n}\t{label}\t" ++
      ",".intercalate (uses.map toString).toList)
  IO.FS.writeFile ".lake/route_deps.tsv" ("\n".intercalate rows.toList ++ "\n")
  logInfo m!"Checked {checked.size} declarations including {required.length} Solution targets"

#verify_mix
