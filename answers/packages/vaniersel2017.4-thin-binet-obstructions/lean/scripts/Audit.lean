module

public meta import Lean.Elab.Command
public meta import Lean.DocString
import all ThinBinets.Approx
import all ThinBinets.Asymptotic
import all ThinBinets.Blocks
import all ThinBinets.Blowup
import all ThinBinets.Chain
import all ThinBinets.ChainData
import all ThinBinets.Coarse
import all ThinBinets.Compiling
import all ThinBinets.Counting
import all ThinBinets.Cousins
import all ThinBinets.Defs
import all ThinBinets.Envelope
import all ThinBinets.Exposure
import all ThinBinets.Gap
import all ThinBinets.GapData
import all ThinBinets.Greedy
import all ThinBinets.Lift
import all ThinBinets.LiftData
import all ThinBinets.LocalGap
import all ThinBinets.Moment
import all ThinBinets.Presentation
import all ThinBinets.Ranks
import all ThinBinets.Rectangles
import all ThinBinets.Relative
import all ThinBinets.Round
import all ThinBinets.SampleData
import all ThinBinets.Search
import all ThinBinets.Signs
import all ThinBinets.SparseData
import all ThinBinets.Sweep
import all ThinBinets.Types
import all ThinBinets.Variance
import all ThinBinets.Words
import all ThinBinets
import all ThinBinets.Solution

/-!
# Axiom and dependency audit

Each library module and the Solution are imported with proof bodies visible.
The audit follows the constants used by every declaration, checks the standard
axiom list and records target dependencies in `.lake/route_deps.tsv`.
-/

open Lean Elab Command

namespace Audit

meta def externalResults : List (String × Name) :=
  []

/-- The numbered results of the paper, in the order of the paper. -/
meta def paperResults : List (String × Name) :=
  [("plan_pull", ``ThinBinets.plan_pull),
   ("expr_plan", ``ThinBinets.expr_plan),
   ("plan_expr", ``ThinBinets.plan_expr),
   ("orders", ``ThinBinets.orders),
   ("one_collision", ``ThinBinets.one_collision),
   ("total_collision", ``ThinBinets.total_collision),
   ("grid_approx", ``ThinBinets.grid_approx),
   ("moment_identity", ``ThinBinets.moment_identity),
   ("bad_count_bound", ``ThinBinets.bad_count_bound),
   ("finite_obstruction", ``ThinBinets.finite_obstruction),
   ("read_encode", ``ThinBinets.read_encode),
   ("encode_length", ``ThinBinets.encode_length),
   ("expression_is_encoded", ``ThinBinets.expression_is_encoded),
   ("code_card", ``ThinBinets.code_card),
   ("binet_obstruction", ``ThinBinets.binet_obstruction),
   ("momentGap_pos", ``ThinBinets.momentGap_pos),
   ("prefix_entropy_eventually_lt", ``ThinBinets.prefix_entropy_eventually_lt),
   ("pair_card_cast", ``ThinBinets.pair_card_cast),
   ("power_certificate_of_entropy", ``ThinBinets.power_certificate_of_entropy),
   ("binet_certificate_eventually", ``ThinBinets.binet_certificate_eventually),
   ("asymptotic_third_obstruction", ``ThinBinets.asymptotic_third_obstruction),
   ("sign_moments", ``ThinBinets.sign_moments),
   ("absolute_signs", ``ThinBinets.absolute_signs),
   ("large_cut", ``ThinBinets.large_cut),
   ("expose_bits", ``ThinBinets.expose_bits),
   ("sweep_gain", ``ThinBinets.sweep_gain),
   ("order_gain", ``ThinBinets.order_gain),
   ("realize_order", ``ThinBinets.realize_order),
   ("upper_opt", ``ThinBinets.upper_opt),
   ("sparse_ratio", ``ThinBinets.sparse_ratio),
   ("input_bound", ``ThinBinets.input_bound),
   ("word_lower", ``ThinBinets.word_lower),
   ("jump_moment", ``ThinBinets.jump_moment),
   ("selected_jump", ``ThinBinets.selected_jump),
   ("adjacent", ``ThinBinets.adjacent),
   ("mean_increment", ``ThinBinets.mean_increment),
   ("third_rate", ``ThinBinets.third_rate),
   ("finite_window", ``ThinBinets.finite_window),
   ("orthogonal", ``ThinBinets.orthogonal),
   ("variance_bound", ``ThinBinets.variance_bound),
   ("absolute_bound", ``ThinBinets.absolute_bound),
   ("joint_sample", ``ThinBinets.joint_sample),
   ("greedy_exists", ``ThinBinets.greedy_exists),
   ("telescope", ``ThinBinets.telescope),
   ("template_bound", ``ThinBinets.template_bound),
   ("dense_bound", ``ThinBinets.dense_bound),
   ("trial_count", ``ThinBinets.trial_count),
   ("search_exists", ``ThinBinets.search_exists),
   ("dense_ratio", ``ThinBinets.dense_ratio),
   ("cousin_test", ``ThinBinets.cousin_test),
   ("completeness", ``ThinBinets.completeness),
   ("iid_third", ``ThinBinets.iid_third),
   ("probe_bound", ``ThinBinets.probe_bound),
   ("soundness", ``ThinBinets.soundness),
   ("random_pair", ``ThinBinets.random_pair),
   ("random_order", ``ThinBinets.random_order),
   ("compile_tests", ``ThinBinets.compile_tests),
   ("palette", ``ThinBinets.palette),
   ("sparse_blow", ``ThinBinets.sparse_blow),
   ("rectangle", ``ThinBinets.rectangle),
   ("distortion", ``ThinBinets.distortion),
   ("lift_plan", ``ThinBinets.lift_plan),
   ("project_plan", ``ThinBinets.project_plan),
   ("thin_gap", ``ThinBinets.thin_gap)]

meta def solutionResults : List Name :=
  [``ThinBinetsChallenge.plan_pull,
   ``ThinBinetsChallenge.expr_plan,
   ``ThinBinetsChallenge.plan_expr,
   ``ThinBinetsChallenge.orders,
   ``ThinBinetsChallenge.one_collision,
   ``ThinBinetsChallenge.total_collision,
   ``ThinBinetsChallenge.grid_approx,
   ``ThinBinetsChallenge.moment_identity,
   ``ThinBinetsChallenge.bad_count_bound,
   ``ThinBinetsChallenge.finite_obstruction,
   ``ThinBinetsChallenge.read_encode,
   ``ThinBinetsChallenge.encode_length,
   ``ThinBinetsChallenge.expression_is_encoded,
   ``ThinBinetsChallenge.code_card,
   ``ThinBinetsChallenge.binet_obstruction,
   ``ThinBinetsChallenge.momentGap_pos,
   ``ThinBinetsChallenge.prefix_entropy_eventually_lt,
   ``ThinBinetsChallenge.pair_card_cast,
   ``ThinBinetsChallenge.power_certificate_of_entropy,
   ``ThinBinetsChallenge.binet_certificate_eventually,
   ``ThinBinetsChallenge.asymptotic_third_obstruction,
   ``ThinBinetsChallenge.sign_moments,
   ``ThinBinetsChallenge.absolute_signs,
   ``ThinBinetsChallenge.large_cut,
   ``ThinBinetsChallenge.expose_bits,
   ``ThinBinetsChallenge.sweep_gain,
   ``ThinBinetsChallenge.order_gain,
   ``ThinBinetsChallenge.realize_order,
   ``ThinBinetsChallenge.upper_opt,
   ``ThinBinetsChallenge.sparse_ratio,
   ``ThinBinetsChallenge.input_bound,
   ``ThinBinetsChallenge.word_lower,
   ``ThinBinetsChallenge.jump_moment,
   ``ThinBinetsChallenge.selected_jump,
   ``ThinBinetsChallenge.adjacent,
   ``ThinBinetsChallenge.mean_increment,
   ``ThinBinetsChallenge.third_rate,
   ``ThinBinetsChallenge.finite_window,
   ``ThinBinetsChallenge.orthogonal,
   ``ThinBinetsChallenge.variance_bound,
   ``ThinBinetsChallenge.absolute_bound,
   ``ThinBinetsChallenge.joint_sample,
   ``ThinBinetsChallenge.greedy_exists,
   ``ThinBinetsChallenge.telescope,
   ``ThinBinetsChallenge.template_bound,
   ``ThinBinetsChallenge.dense_bound,
   ``ThinBinetsChallenge.trial_count,
   ``ThinBinetsChallenge.search_exists,
   ``ThinBinetsChallenge.dense_ratio,
   ``ThinBinetsChallenge.cousin_test,
   ``ThinBinetsChallenge.completeness,
   ``ThinBinetsChallenge.iid_third,
   ``ThinBinetsChallenge.probe_bound,
   ``ThinBinetsChallenge.soundness,
   ``ThinBinetsChallenge.random_pair,
   ``ThinBinetsChallenge.random_order,
   ``ThinBinetsChallenge.compile_tests,
   ``ThinBinetsChallenge.palette,
   ``ThinBinetsChallenge.sparse_blow,
   ``ThinBinetsChallenge.rectangle,
   ``ThinBinetsChallenge.distortion,
   ``ThinBinetsChallenge.lift_plan,
   ``ThinBinetsChallenge.project_plan,
   ``ThinBinetsChallenge.thin_gap]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def isLibraryModule (m : Name) : Bool :=
  (`ThinBinets).isPrefixOf m && m != `ThinBinets.Challenge

/-- The constants declared in the library. -/
meta def libraryConstants (env : Environment) : NameSet := Id.run do
  let mut s : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if isLibraryModule m then
      for c in d.constNames do
        s := s.insert c
  return s

/-- The constants used by the type and the value of `c`. -/
meta def usedConstants (env : Environment) (c : Name) : Array Name :=
  match env.find? c with
  | some (.thmInfo t) => t.type.getUsedConstants ++ t.value.getUsedConstants
  | some (.defnInfo d) => d.type.getUsedConstants ++ d.value.getUsedConstants
  | some (.opaqueInfo o) => o.type.getUsedConstants ++ o.value.getUsedConstants
  | some (.inductInfo i) => i.type.getUsedConstants ++ i.ctors.toArray
  | some ci => ci.type.getUsedConstants
  | none => #[]

/-- The external results reached from `root` through constants of the library, without looking
inside the proofs of the external results themselves. `deps` caches the constants of the library
that each constant uses, across calls. -/
meta def externalUses (env : Environment) (library : NameSet) (deps : NameMap (Array Name))
    (root : Name) :
    List Name × NameMap (Array Name) := Id.run do
  let externals := externalResults.map (·.2)
  let mut deps := deps
  let mut visited : NameSet := {}
  let mut stack : List Name := [root]
  let mut found : NameSet := {}
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c then continue
      visited := visited.insert c
      if c != root && externals.contains c then
        found := found.insert c
        continue
      let ds := match deps.find? c with
        | some ds => ds
        | none => (usedConstants env c).filter library.contains
      deps := deps.insert c ds
      for d in ds do
        if !visited.contains d then stack := d :: stack
  return (externalResults.filterMap fun (_, n) => if found.contains n then some n else none, deps)

/-- Where `#audit` writes the routes, relative to the project root (`.lake/` is not committed). -/
meta def routeFile : System.FilePath := ".lake/route_deps.tsv"

/-- The numbered results the proof of `root` reaches from it through constants
of the library, without looking inside the proofs of numbered results themselves. -/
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

/-- A code span without spaces or commas in the docstring of `c` can be its TeX label. -/
meta def docLabels (env : Environment) (c : Name) : IO (Array String) := do
  let some doc ← findDocString? env c | return #[]
  let mut out : Array String := #[]
  let mut inside := false
  for part in doc.splitOn "`" do
    if inside && !part.isEmpty && !part.any (fun ch => ch.isWhitespace || ch == ',') then
      out := out.push part
    inside := !inside
  return out

elab "#audit" : command => do
  let env ← getEnv
  let mut bad : Array Name := #[]
  let library := libraryConstants env
  let mut deps : NameMap (Array Name) := {}
  let mut rows : Array String := #["| Result | Lean | Results from prior work used | Axioms |",
    "| --- | --- | --- | --- |"]
  for (label, n) in paperResults do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
    let (uses, deps') := externalUses env library deps n
    deps := deps'
    let usesStr := if uses.isEmpty then "none" else ", ".intercalate (uses.map fun u => s!"`{u}`")
    let axStr := ", ".intercalate (axs.toList.map toString)
    rows := rows.push s!"| {label} | `{n}` | {usesStr} | {axStr} |"
  for n in solutionResults ++ externalResults.map (·.2) do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
  -- Every declaration of the library, including private and auxiliary ones.
  for c in library do
    let axs ← liftCoreM <| collectAxioms c
    if axs.any (!standardAxioms.contains ·) then bad := bad.push c
  -- Each route lists the docstring labels and dependencies of a numbered result.
  let results : NameSet := paperResults.foldl (fun s p => s.insert p.2) {}
  let mut routes : Array String := #[]
  for (label, n) in paperResults do
    let labels ← docLabels env n
    let uses := resultUses env library results n
    routes := routes.push (s!"{label}\t{n}\t{",".intercalate labels.toList}\t" ++
      ",".intercalate (uses.map toString).toList)
  IO.FS.createDirAll ".lake"
  IO.FS.writeFile routeFile ("\n".intercalate routes.toList ++ "\n")
  logInfo ("\n".intercalate rows.toList ++
    s!"\n\nChecked {library.size} declarations of the library: " ++
    (if bad.isEmpty then "all use only the standard axioms." else "see the error."))
  unless bad.isEmpty do
    throwError m!"non-standard axioms used by: {bad}"

end Audit

#audit
