# Lean formalization

The library entry point is [NetworkPrecision.lean](lean/NetworkPrecision.lean). [Core](lean/NetworkPrecision/Core.lean) describes the graph, finite draw array, genealogy, switching traversal, integer calendar and sampling experiments. [Common](lean/NetworkPrecision/Common.lean) defines the route shift, graph display by reachability, weighted laws, protected mass, likelihood products and rational simulation quantities.

The [Challenge](lean/palomar/NetworkPrecision/Challenge.lean) imports the definitions. The [Solution](lean/palomar/NetworkPrecision/Solution.lean) imports the proof library. Public targets in `NetworkPrecision` use proofs in `NetworkPrecision.Proof`. The calendar proof is independent of the enumeration and decidable equality on leaf labels. The exported calendar statement takes the same typeclass parameters as the other binary-network targets.

[The proof map](docs/FORMALIZATION.md) describes what Lean checks. The [statement index](docs/theorem-map.tsv) connects numbered results to [Comparator](lean/palomar/NetworkPrecision/comparator.json) and the [metadata](lean/palomar/NetworkPrecision/formalization.yaml). [Verification](VERIFICATION.md) gives the commands for building and checking the library.
