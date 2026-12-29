module

public import TreeThresholds.HornDefs

set_option autoImplicit false

@[expose] public section

namespace TreeThresholdsDraft
open Finset Relation

variable {X : Type*} [Fintype X] [DecidableEq X]

inductive Rises (T : RankedTree X) : Finset X → ℕ → Prop
  | base {a} : a ∈ T.clusters → Rises T a 0
  | step {a b n} : Rises T a n → a ⊂ b → b ∈ T.clusters → Rises T b (n+1)

noncomputable def Longest (T : RankedTree X) (c : Finset X) : ℕ := by
  classical
  exact Nat.findGreatest (Rises T c) (T.rank c)

end TreeThresholdsDraft
