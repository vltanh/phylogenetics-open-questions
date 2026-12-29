# Common displayed trees of level-one networks in linear time

**A nonempty intersection of rooted binary level-one display sets is itself a level-one display set.** For a family on the same taxa, each input can represent the intersection by fixing the reticulation choices forced in all successful switchings and leaving every other choice free.

The [paper](docs/paper.pdf) answers `docker2019.1`. A cluster of any switching tree is already present when all switches are zero or when all are one. Its presence is constant or depends on one bit. Comparing these indicators with one reference gives a signed graph. Its components yield a common tree or a closed walk of odd parity, the exact number of distinct common trees and a minimum-cost tuple of switchings. The decision and construction algorithms use linear time and space on indexed graphs. The optional signed rational costs require additional arithmetic.

## Run the graph solver

```sh
python3 -B checks/common_tree.py checks/example.json
python3 -B checks/common_tree.py --method triples checks/example.json
python3 -B checks/verify.py
```

The [example](checks/example.json) gives the input format. Supply a nonempty `networks` list with `root`, directed `edges` and a `leaves` mapping from terminal vertices to taxon labels. Use distinct text identifiers in each network. A `switch_costs` entry gives the costs in lexicographic order of the reticulation's parents. The default cost is zero. Strings such as `"-3/7"` give exact rational values. Use a file path or send JSON on standard input.

On success, `common_tree` uses nested sibling pairs. The fields `switchings` and `minimum_total_switch_cost` describe a least-cost witness. The `common_tree_count` counts labelled topologies. The `fixed_switches` maps describe every successful switching in each input, with unspecified bits free. The output `common_network` realizes precisely the shared trees and carries no costs. On failure, `obstruction` gives the signed walk with the source of each constraint. The [solver](checks/common_tree.py) uses interval grouping by default and offers a rooted-triple comparison with binary lifting.

## Proof and verification

The [research summary](RESEARCH.md) gives the source conventions and the proof idea. The [formalization guide](docs/FORMALIZATION.md) relates the [manuscript](docs/paper.tex) to the [proofs](lean/CommonLevelOne), [statement map](docs/theorem-map.tsv) and [Comparator configuration](lean/palomar/CommonLevelOne/comparator.json). See [local verification](SUBMISSION.md) for the kernel, graph and archive checks.

The Lean proofs start at gall port lists and valid substitution blocks. The conversion of indexed graphs to blocks, the clade bounds read from the sides of a gall, and the runtime analysis are given in the paper.
