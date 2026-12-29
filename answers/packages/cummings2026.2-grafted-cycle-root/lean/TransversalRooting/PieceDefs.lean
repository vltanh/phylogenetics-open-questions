module

public import TransversalRooting.Defs

@[expose] public noncomputable section

namespace TransversalRooting


/-- A binary address names an edge of a piece, with the empty address at the anchor. -/
abbrev Address := List Bool

/-- Both branches of each internal address have terminal representatives. -/
def Branching {L : Type*} (path : L → Address) : Prop :=
  ∀ (p : Address) (x : L), p <+: path x → p ≠ path x →
    ∀ b : Bool, ∃ y : L, p ++ [b] <+: path y

/-- The common part of the paths from the anchor. -/
def sharedPath : Address → Address → Address
  | a :: u, b :: v => if a = b then a :: sharedPath u v else []
  | _, _ => []

/-- The direction at the distal vertex of edge p. None is the direction of the anchor. -/
def direction (p e : Address) : Option Bool :=
  if p <+: e then (e.drop p.length).head? else none

/-- Positivity on the chain from the anchor to the root. -/
def IncreasingTo (e : Address) (d : Address → ℝ) : Prop :=
  ∀ u v : Address, u <+: v → v <+: e → u ≠ v → d u < d v

/-- Compare two measured attenuations, the false branch first. -/
def probe (x y : ℝ) : Option Bool :=
  if x < y then some false else if y < x then some true else none

/-- A query is permitted only at a fork represented by a strict prefix.
The index bounds the number of directional queries on any path. -/
inductive RootPlan (allowed : Address → Prop) : ℕ → Type where
  | leaf {q : ℕ} (e : Address) : RootPlan allowed q
  | fork {q : ℕ} (p : Address) (valid : allowed p)
      (next : Option Bool → RootPlan allowed q) : RootPlan allowed (q+1)

def RootPlan.run {allowed : Address → Prop} {q : ℕ}
    (plan : RootPlan allowed q) (ask : Address → Option Bool) : Address :=
  match plan with
  | .leaf e => e
  | .fork p _ next => (next (ask p)).run ask

end TransversalRooting
