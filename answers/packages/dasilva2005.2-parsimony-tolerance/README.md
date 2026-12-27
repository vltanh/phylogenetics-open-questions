# Local-threshold multiple pairing under maximum parsimony

This draft answers `dasilva2005.2` by transferring the original MNJ
per-parent rule to weighted unordered parsimony. It retains all
joins within a chosen threshold of the best join from the *same*
unresolved star. The next comparison is performed independently on
each surviving forest. [Da Silva et al., pp. 529–530 and 533](https://www.geneticsmr.org/articles/a-multineighborjoining-approach-for-phylogenetic-tree-reconstruction-and-visualization.pdf)

The modal-mask formula computes the exact per-character join gain.
A minimax recursion keeps the smallest tolerance required to reach
each forest and each reported unrooted topology. It also records a
witness history. In compatible unambiguous binary data, tolerance
zero enumerates exactly the perfect binary refinements. A direct
count uses the vertices of the split tree without enumerating histories.

## Run

Python 3.10+ and the standard library suffice. From this directory:

```sh
python checks/parsimony.py checks/example.json --tolerance 1
python checks/parsimony.py checks/example.json --relative --tolerance 1/11
python checks/verify.py
```

The example has optimum score 10. Every zero-tolerance output has
score 11. The exact minimum tolerance for an optimum is one step
absolutely or `1/11` relatively.

Supply a JSON object with a list `taxa` of unique names and a list
`characters`. Each character gives `states` in taxon order. A tip
state can be a string, an integer, or a nonempty list of allowed
states. Optional `weight` defaults to 1 and can be a nonnegative
rational string. The search uses unit change cost within each
character, multiplied by its supplied weight.

`--tolerance` defaults to 0. A numeric value is an inclusive cap.
Use `--relative` to divide regret by the best child score of the
same current star. `--tolerance all` explores all finite regrets.
Each result has an exact fitness, minimum tolerance, unrooted
Newick, nontrivial splits and witness joins.

For compatible unambiguous binary characters, `--count-only` with
zero tolerance computes the common tree score and number of possible
outputs directly from the hierarchy of compatible splits. The
general enumeration may still be exponential. The guarantee for
every threshold is exact selection under the local rule. For
incompatible characters, the returned set can omit global optima.

## Artifacts

- [Draft paper](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Executable](checks/parsimony.py) and [independent checks](checks/verify.py)
- [Source audit](SOURCE_AUDIT.md)
- [Lean definitions](lean/ToleranceParsimony/Defs.lean) and [proofs](lean/ToleranceParsimony/Main.lean)
- [Standalone Palomar source](submission/palomar-submission.tar.gz) and [checksum](submission/SHA256SUMS)

Lean verifies the attachment minimum and joined Fitch mask, exact modal-state gain, finite-threshold reachability recurrence, compatible-side exchange facts, and sharp five-taxon thresholds. The manuscript proves the assembly of perfect refinements and the split-tree counting formula.

Run `lake build` and `lake env lean scripts/Audit.lean` from `lean/`. The [Comparator configuration](lean/palomar/ToleranceParsimony/comparator.json) and [formalization metadata](lean/palomar/ToleranceParsimony/formalization.yaml) describe the registered declarations.

Ana Estela A. da Silva, Wilfredo J. P. Villanueva, Helder Knidel,
Vinícius Bonato, Sérgio F. dos Reis and Fernando J. Von Zuben
posed the question. The-Anh Vu-Le directed the research.
OpenAI Codex developed the arguments, prototype, independent
checks and Lean proofs.
