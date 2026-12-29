module

public import OneComponentNormal.Main
public meta import OneComponentNormal.CountingDefs
public meta import OneComponentNormal.TableDefs

@[expose] public section

open OneComponentNormal.Core

def main : IO Unit := do
  unless (List.range 5).map (scalarNetworkCount 4) = [15, 48, 24, 0, 0] do
    throw (IO.userError "Reference scalar example failed.")
  for n in [:11] do
    for k in [:n + 2] do
      let c := tabulated n k
      if n ≤ 4 ∧ c ≠ scalarNetworkCount n k then
        throw (IO.userError s!"Reference disagreement at {n}, {k}.")
      IO.println s!"{n} {k} {c}"
  for (n, k) in [(20, 5), (20, 10), (30, 15)] do
    IO.println s!"{n} {k} {tabulated n k}"
