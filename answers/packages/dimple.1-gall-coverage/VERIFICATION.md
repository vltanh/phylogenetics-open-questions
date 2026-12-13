# Verification

Run from this package directory with Python 3.10 or newer.

```sh
python checks/verify.py
python checks/build_archive.py
sha256sum -c palomar-source.sha256
```

The exact test builds and reduces rooted graph topologies. Exhaustive gall checks through six ports include 2,517 full trinet decks, 23,553 anchored pair observations and 1,428 restrictions witnessing the invisibility of the missing-triple swaps. The verifier compares 3,840 nested restrictions on 240 synthetic rooted binary DAGs with up to three reticulations. It checks all 14 nonempty proper restrictions and the common star guide of the published level-three pair.

The timetable checks cover 169 schedule cases and 16,384 raw first-fit permutations. A separate exhaustive enumeration checks 15 random probabilities for singleton packing and the exact capacity threshold on 28 weighted-item profiles. The deterministic counters are in [results.json](checks/results.json).

The Lean draft specifies the port-word model, the two gall coverage theorems, transport from any transitive full-trinet encoding, modular matching, per-partition capacity, the quadratic schedule and the weighted item prefix condition. The paper gives graph reduction, the connection to published full-trinet encoding theorems and the random probability argument. These external results are hypotheses of the abstract Lean theorem. The eight Solution proofs are unfinished. Lean and Comparator were deferred and the project was only statically checked.
