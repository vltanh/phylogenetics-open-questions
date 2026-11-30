import PairwiseInformation.Defs

open PairwiseInformation

/-- Run with `lake env lean --run scripts/Enumerate.lean N D12 D13 D23`. -/
def main (args : List String) : IO UInt32 := do
  match args.map String.toNat? with
  | [some n, some d12, some d13, some d23] =>
    let s : Summary := ⟨n, d12, d13, d23⟩
    let xs := directFibre s
    IO.println s!"Compatible count vectors: {xs.card}"
    let dmax := max d12 (max d13 d23)
    if dmax ≤ n then
      let lo := n - (d12 + d13 + d23) / 2
      let hi := n - dmax
      for k in List.range (hi + 1 - lo) do
        let x := reconstruct s (lo + k)
        IO.println s!"({x.a}, {x.b}, {x.c}, {x.d}, {x.e})"
    return 0
  | _ =>
    IO.eprintln "Usage: lake env lean --run scripts/Enumerate.lean N D12 D13 D23"
    IO.eprintln "All four inputs must be nonnegative integers."
    return 1
