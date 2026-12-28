# Rooted transfer proofs

[Definitions](TransferRatio/Defs.lean) use binary fork expressions, cluster families and leaf labels below `n`, reserving `n` for the marker. The [Solution](palomar/TransferRatio/Solution.lean) instantiates the independent [Challenge](palomar/TransferRatio/Challenge.lean). The Challenge contains statement placeholders.

* [Attach](TransferRatio/Attach.lean) and [Optimum](TransferRatio/Optimum.lean) project marked forests and characterize common visible lifts.
* [Moves](TransferRatio/Moves.lean) follows a path by refining a forest at each cut. [Neighbor](TransferRatio/Neighbor.lean) chooses the partner in the target. [Place](TransferRatio/Place.lean) constructs a graft and proves separation. [Merge](TransferRatio/Merge.lean) gives a path and proves the distance formula.
* [Paint](TransferRatio/Paint.lean) proves the count invariant. [Front](TransferRatio/Front.lean) identifies visible blocks and proves the receiver test.
* [Results](TransferRatio/Results.lean) gives the distance bounds and transfer implications. `MachineGoals.quadratic_approximation` and `MachineGoals.linear_receivers` specify program existence. `quadratic_transfer` assumes `QuadraticOutput`, and `linear_transfer` assumes `ScanOutput`. Existence of the programs is unproved in Lean.

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.
