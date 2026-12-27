# Verification

Run from this package directory with Python 3.10 or newer.

```sh
python checks/verify.py
python checks/build_archive.py
sha256sum -c palomar-source.sha256
```

The exact test builds and reduces rooted graph topologies. It checks gall trinet decks, anchored pairs, missing-triple swaps, composition of restrictions, and the restrictions and common star guide of the published level-three pair. Timetable tests compare raw first-fit permutations and weighted-item profiles with the capacity threshold. See the [deterministic output](checks/results.json).

The Lean gall model records the two arms up to exchange while the hybrid is present. When the hybrid is omitted, the selected set and the suffix clusters of size at least two represent the rooted tree. The terminal pair of an arm forms an unordered cherry.

Lean proofs cover the terminal swap, transfer of a transitive full-trinet encoding, disjointness of distinct block triples of the same color and the capacity test for a prescribed prefix. The transfer assumes transitivity and injectivity of the full deck. The manuscript justifies restriction transitivity and invokes the applicable encoding theorems. The gall coverage equivalences, partition bound and quadratic schedule remain proof targets.
