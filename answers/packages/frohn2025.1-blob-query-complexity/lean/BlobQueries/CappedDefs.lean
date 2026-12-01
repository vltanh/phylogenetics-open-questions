module

public import BlobQueries.CountedDefs

@[expose] public section

namespace BlobQueries

/-- Execute at most `budget` requests. A completed program returns its value
even at zero remaining budget; the next request at zero returns failure. -/
def limitProgram {κ α : Type} : Nat → OracleProgram κ α → OracleProgram κ (Option α)
  | _, .done value => .done (some value)
  | 0, .ask _ _ => .done none
  | budget + 1, .ask query next =>
      .ask query (fun answer => limitProgram budget (next answer))

end BlobQueries
