module

public import RootedEdgeSupport.GraphModel
public import RootedEdgeSupport.Counts
public import Mathlib.Data.Finset.Union

@[expose] public section

noncomputable section

namespace RootedEdgeSupport

universe u v w


namespace Net

open Finset

variable {A : Type u}


variable [DecidableEq A]

def vertices (G : Graph A) : Finset (Node A) :=
  G.biUnion (fun t => (endpoints t.1).toFinset)

def connected (G : Graph A) : Prop :=
  ∀ x ∈ vertices G, ∀ y ∈ vertices G, ∃ n, MovePath (under G) x y n

def covers (G : Graph A) (r : ℕ) : Prop :=
  ∀ t ∈ G, ∀ u ∈ G, inside G t.1 r u.1

open Classical in
def matched (r : ℕ) (simple : Bool) (G H : Graph A) : ℕ :=
  overlap G H (context r simple G) (context r simple H)

end Net

end RootedEdgeSupport
