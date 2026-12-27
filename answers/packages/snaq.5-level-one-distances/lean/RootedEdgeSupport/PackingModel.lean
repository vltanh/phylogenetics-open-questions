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

def slots (l : Link A) (n : ℕ) : Graph A := (range n).image (fun i => (l,i))

def pack {E : Type v} (S : Finset E) (f : E → Link A) : Graph A :=
  (keys S f).biUnion (fun l => slots l (copies S f l).card)

def undirect (t : Token A) : Link A := .inl (endpoints t.1)

def unsigned (G : Graph A) : Graph A := pack G undirect

end Net

end RootedEdgeSupport
