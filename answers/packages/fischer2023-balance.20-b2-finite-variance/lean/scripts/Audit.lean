module
public meta import Lean
import all B2Variance.Comparison
import all B2Variance.Defs
import all B2Variance.FiniteSums
import all B2Variance.Main
import all B2Variance.PDABridge
import all B2Variance.Shapes
import all B2Variance.Uniform
import all B2Variance.UniformSeries
import all B2Variance.Yule
import all B2Variance.Solution

open Lean Elab Command

run_cmd do
  let mods : List Name := [`B2Variance.Comparison, `B2Variance.Defs, `B2Variance.FiniteSums, `B2Variance.Main, `B2Variance.PDABridge, `B2Variance.Shapes, `B2Variance.Uniform, `B2Variance.UniformSeries, `B2Variance.Yule, `B2Variance.Solution]
  let req : List Name := [`B2VarianceChallenge.growth_moments, `B2VarianceChallenge.yule_mean, `B2VarianceChallenge.yule_collision, `B2VarianceChallenge.yule_variance, `B2VarianceChallenge.shapes_nodup, `B2VarianceChallenge.uniform_root_split, `B2VarianceChallenge.pdaSplit_catalan, `B2VarianceChallenge.pda_eq_uniform, `B2VarianceChallenge.square_series_closed, `B2VarianceChallenge.dRec_eq_closed, `B2VarianceChallenge.pda_mean, `B2VarianceChallenge.pda_variance, `B2VarianceChallenge.pda_variance_step, `B2VarianceChallenge.entropy_iso, `B2VarianceChallenge.central_lower, `B2VarianceChallenge.harmonic2_lower, `B2VarianceChallenge.yule_envelope, `B2VarianceChallenge.pda_exceeds_yule, `B2VarianceChallenge.variance_crossing, `B2VarianceChallenge.yule_strict, `B2VarianceChallenge.pda_strict]
  let env ← getEnv
  let mut tested : NameSet := {}
  let mut present : NameSet := {}
  for nm in env.header.moduleNames, md in env.header.moduleData do
    if mods.contains nm then
      present := present.insert nm
      for decl in md.constNames do
        unless tested.contains decl do
          tested := tested.insert decl
          let axioms ← liftCoreM <| collectAxioms decl
          for a in axioms do
            unless a == `propext || a == `Classical.choice || a == `Quot.sound do
              throwError m!"{decl} uses {a}"
  for nm in mods do
    unless present.contains nm do throwError m!"missing module {nm}"
  for n in req do
    unless env.contains n do throwError m!"missing declaration {n}"
    let axioms ← liftCoreM <| collectAxioms n
    for a in axioms do
      unless a == `propext || a == `Classical.choice || a == `Quot.sound do
        throwError m!"{n} uses {a}"
  logInfo m!"Checked {tested.size} declarations"
