module

public import BlobQueries.GraphDefs

@[expose] public section

noncomputable section

namespace BlobQueries.Network

open Finset

variable {α V : Type} [DecidableEq V] {N : Model α V}


variable [DecidableEq α]

/-- The split test operates on the active arcs of the queried ancestor graph. -/
def Model.oracle (N : Model α V) (q : QuartetRequest α) : Answer := by
  classical
  exact if N.Resolved q.a q.b q.c q.d then .first
    else if N.Resolved q.a q.c q.b q.d then .second
    else if N.Resolved q.a q.d q.b q.c then .third
    else .unresolved

def Model.sides (N : Model α V) (Y : Finset α) : Finset (Finset α) := by
  classical
  exact Y.powerset.filter (N.Split Y)

end BlobQueries.Network
