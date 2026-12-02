# Partition and quartet decompositions of breakpoint invariants

Answer package for [sankoff1999.3](../../../questions/sankoff1999.3.json). The [paper](docs/paper.pdf) constructs a full linear invariant basis for the Sankoff–Blanchette breakpoint successor model when the alphabet has at least as many states as there are species. Recursive forest bookkeeping gives 114 basis relations at six species. For topology recovery, a separate quartet algorithm works with at least four successor states and any number of species, provided each matching quartet has positive expected contrast. [Source audit](docs/sources.md)

The full basis uses normalized successor equality patterns. The model allows a different set of edge retentions per successor slot on the same tree. The quartet theorem concerns expected frequencies. In applications, a positive empirical contrast alone supplies no statistical guarantee.

The reference implementation requires Python 3.10 or later and uses the standard library. It accepts numbered leaves starting at zero. For weighted trees, supply triples of endpoint labels and exact [fractions](https://docs.python.org/3/library/fractions.html) in `[0, 1]`. For signed circular orders, `successor_slots` takes one ordering per species on a common gene set and produces the columns for `quartet_scores`. Pass `2 * g - 2` as the alphabet size for `g` signed genes. `reconstruct_quartets` takes a complete map of chosen binary splits and checks their compatibility.

```sh
python scripts/successor_partitions.py
python checks/verify.py
```

The checker compares the recursive forest weights with independent edge-mask enumeration. It also verifies inversion, the printed five-leaf relations and their rank, all expected quartet splits on the tested trees, and signed successor coding. [Recorded results](checks/results.json)

The draft Lean project states ten targets covering the basis, subtree recursion, and quartet decomposition. All ten proofs remain unfinished. Lean compilation and the Palomar Comparator were deferred. The standalone [Palomar source archive](palomar-source.zip) includes the pinned project, Challenge and Solution, Comparator configuration, manuscript, reference implementation and checks.
