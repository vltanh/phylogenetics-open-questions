module

public import FixedTierMixing.ChainDefs

set_option autoImplicit false

@[expose] public section

namespace FixedTierMixing

open Finset
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Expected waiting time, truncated at the horizon. Hitting at time zero counts. -/
noncomputable def cappedWait (P : Kernel V) (S : Finset V) : ℕ → V → ℝ
  | 0, _ => 0
  | t+1, x => if x ∈ S then 0 else 1 + act P (cappedWait P S t) x

/-- A return takes a step before testing the boundary. -/
noncomputable def returnTime (P : Kernel V) (S : Finset V) (x : V) : ℝ :=
  ⨆ t : ℕ, 1 + act P (cappedWait P S t) x

end FixedTierMixing
