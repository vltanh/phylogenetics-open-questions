# Bridge markers and exact symmetry counts for binary semi-directed networks

The [paper](docs/paper.pdf) and its [source](docs/paper.tex) give an exact
isomorphism test on binary single-rootable semi-directed networks, including
parallel occurrences and the exceptional root loop. The algorithm aligns
bridge endpoints and compares the remaining vertices in each blob. A
blob of rank $r\ge 1$ gives a coloured simple graph with maximum degree
three and at most $8(r-1)$ vertices. Every nonzero count of vertex maps
is a power of two.

For ranked labels the [pair solver](pair_count.py) takes
$O(N+\sum_{B:r_B\ge2}r_B 2^{\lfloor w_B/4\rfloor})$ time, where
$w_B$ counts vertices still in cells larger than pairs after refining
the free core. Pairs give parity constraints. If the unresolved size
is bounded per blob the total time is linear, even with arbitrarily high
rank and exponentially many symmetries. The paper gives deterministic
polynomial estimates using the trivalent algorithm of Galil et al.
The [measurements](checks/benchmark.json) use BLISS on synthetic inputs,
including a single blob with exponentially many automorphisms. They
leave worst-case practical performance on unrestricted inputs open.

## Run a comparison

Python 3.10 or later suffices for the direct search and the pair solver. The optional BLISS
backend and its timing script use Python igraph.

```sh
python3 -B blob_iso.py --backend pairs examples/four-blobs.json
python3 -B blob_iso.py --decision examples/four-blobs.json examples/four-blobs.json
python3 -B checks/verify.py
python3 -B checks/pairs.py
python3 -B checks/time_pairs.py
```

One path requests automorphisms. Two paths compare the supplied networks.
Each JSON object has a `leaves` dictionary from taxon names to distinct
vertex identifiers and an `edges` list of `[u, v, directed]` triples. Use
a Boolean direction flag, put the tail first on an arc and repeat triples
for parallel occurrences. Inputs must be valid binary semi-directed
networks. The parser checks degrees, connectivity and bridge conditions.
It does not search for a rooted partner. The output gives existence, the
exact count as a decimal string and the nonunit factors. The example has
count 16. Use `--decision` for existence alone.

```sh
python3 -m pip install igraph==1.0.0
python3 -B blob_iso.py --backend bliss examples/four-blobs.json
python3 -B checks/verify.py
python3 -B checks/benchmark.py
```

Select `--backend python` for direct traversal, `--backend pairs` for
refinement and parity, or `--backend bliss` for the coloured simple-graph
solver. The default uses the pair solver, switching to BLISS when available
if the unresolved size exceeds 28. This cutoff is a heuristic. The program
uses comparison sorting on arbitrary leaf strings and exact dictionary keys.

The [checks](checks/verify.py) compare with whole-graph permutations,
verify bridge deletion directly and exercise long branches, repeated
taxon-free sides and independent factors. With igraph installed they
compare against the coloured and [plain](checks/uncoloured.py) graph
expansions. The [timing script](checks/benchmark.py) records paired
decision and count timings for relabelled copies, distinguished label
swaps and a family of highly symmetric blobs. [Parity tests](checks/pairs.py)
cover inconsistent cycles, forced alignments and branches. The
[layer timings](checks/pair_timings.json) include the exact count
$2^{5000}$ on a blob of rank 10000.

## Lean and reproducibility

The [proof map](docs/FORMALIZATION.md) describes the graph model,
correspondence, rank and stabiliser proofs. From `lean/` run

```sh
lake build
lake env lean -DwarningAsError=true scripts/Audit.lean
python3 -B scripts/sync_targets.py --check
python3 -B scripts/update_metadata.py --check
```

The metadata script uses PyYAML. The [Challenge](lean/palomar/BlobIsomorphism/Challenge.lean)
states the targets over the definitions. The [Solution](lean/palomar/BlobIsomorphism/Solution.lean)
uses the library proofs. The [Comparator configuration](lean/palomar/BlobIsomorphism/comparator.json)
and [formalization metadata](lean/palomar/BlobIsomorphism/formalization.yaml)
accompany the [source archive](submission/palomar-submission.tar.gz)
and [checksum](submission/SHA256SUMS). Run `python3 -B checks/package_submission.py`
from the package root to verify the archive.

The question is due to Leo van Iersel, Remie Janssen, Mark Jones,
Yukihiro Murakami and Christopher Reichling. The-Anh Vu-Le directed
the work with assistance from OpenAI Codex.
