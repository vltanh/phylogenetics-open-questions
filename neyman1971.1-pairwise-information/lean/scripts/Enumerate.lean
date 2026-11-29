import PairwiseInformation.Defs

open PairwiseInformation

/-- Run with `lake env lean --run scripts/Enumerate.lean N D12 D13 D23`. -/
def main (args : List String) : IO UInt32 := do
  match args.map String.toNat? with
  | [some n, some d12, some d13, some d23] =>
    let xs := directFibre ⟨n, d12, d13, d23⟩
    IO.println s!"Compatible count vectors: {xs.card}"
    IO.println (reprStr xs)
    return 0
  | _ =>
    IO.eprintln "Usage: lake env lean --run scripts/Enumerate.lean N D12 D13 D23"
    IO.eprintln "All four inputs must be nonnegative integers."
    return 1
