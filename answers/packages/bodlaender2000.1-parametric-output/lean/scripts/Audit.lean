module
public meta import Lean.Elab.Command
import all Alloc.Bags
import all Alloc.Capacity
import all Alloc.Contact
import all Alloc.Count
import all Alloc.Defs
import all Alloc.Exchange
import all Alloc.Intervals
import all Alloc.Rate
import all Alloc.Window
import all Alloc.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`Alloc.Bags, `Alloc.Capacity, `Alloc.Contact, `Alloc.Count, `Alloc.Defs, `Alloc.Exchange, `Alloc.Intervals, `Alloc.Rate, `Alloc.Window, `Alloc.Solution]
  let required : List Name := [`AllocChallenge.no_return, `AllocChallenge.miss, `AllocChallenge.fresh, `AllocChallenge.common, `AllocChallenge.agreement, `AllocChallenge.spare, `AllocChallenge.augment, `AllocChallenge.flip_mem, `AllocChallenge.variation, `AllocChallenge.meetings, `AllocChallenge.calm, `AllocChallenge.line_interval, `AllocChallenge.exchange, `AllocChallenge.concentrate, `AllocChallenge.charged, `AllocChallenge.count, `AllocChallenge.window_cost, `AllocChallenge.overlay, `AllocChallenge.active, `AllocChallenge.envelope, `AllocChallenge.exponent, `AllocChallenge.near_linear, `AllocChallenge.accumulate, `AllocChallenge.overlap, `AllocChallenge.allocation, `AllocChallenge.lattice, `AllocChallenge.penalty, `AllocChallenge.scarce, `AllocChallenge.frequency, `AllocChallenge.join_count, `AllocChallenge.split_cost, `AllocChallenge.local_row]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : NameSet := {}
  for name in required do
    unless env.contains name do
      throwError "Solution declaration missing"
  for m in env.header.moduleNames, d in env.header.moduleData do
    if included.contains m then
      for c in d.constNames do
        unless checked.contains c do
          checked := checked.insert c
          let used ← liftCoreM <| collectAxioms c
          unless used.all allowed.contains do
            throwError m!"{c} uses nonstandard axioms {used}"
  for name in required do
    unless checked.contains name do
      throwError "Solution declaration bypassed the library axiom check"
  logInfo m!"Checked {checked.size} declarations including {required.length} Solution targets"

#verify_pr
