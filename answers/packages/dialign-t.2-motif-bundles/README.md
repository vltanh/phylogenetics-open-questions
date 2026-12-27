# Whole-motif rewards in a segment-based profile merge

This partial answer to `dialign-t.2` assembles local multirow motifs in a
merge of two fixed ordered profiles. It rewards a supplied motif only after
all its required matches are realized. An exact sparse sweep handles motifs
that project to consecutive diagonals. Two-pair gapped motifs already give
an NP-complete optimization decision problem. A run-splitting relaxation
returns certified lower and upper scores for gapped input.

The result addresses the assembly step for supplied weights and fixed
profiles. Candidate generation, integration in native DIALIGN, and measured
sensitivity on biological benchmarks remain open. [Original question,
p. 11](https://doi.org/10.1186/1471-2105-6-66)

## Run

Python 3.10+ and the standard library suffice. From this directory:

```sh
python checks/motifs.py checks/example.json
python checks/verify.py
```

The example merges an alignment of two rows with another alignment of two
rows. It realizes both overlapping motifs for a certified score of 8.
Choosing by descending individual motif weight would keep a conflicting
motif of weight 7.

Provide two maps from distinct row names to aligned strings in `profiles`.
A motif's `columns` lists maps from row names to one-based *ungapped*
residue coordinates. Each local column can specify several residues from
each child. These must already occupy a single column within that child,
and the local motif must respect both orders. Include a nonnegative
`weight` and a unique `id` with each motif. A motif may omit individual
rows. The merge preserves the original child profiles and adds the chosen
cross-profile matches.

For already projected evidence, provide either `profiles` or two implicit
column counts in `shape`, and specify each bundle with one of the
following fields:

- `run` gives the one-based left and right starting columns and the length
  of a single consecutive diagonal.
- `pairs` gives a list of one-based pairs in strictly increasing order on
  both axes. Gaps may occur between required column pairs.

The result includes an exact rational score interval, the full bundles
realized by the displayed candidate, and a compact list of matched runs.
If literal profiles are supplied, it also gives all merged rows. Column
matches express required positive correspondences. Supplied local gaps do
not prohibit additional matches in the merge.

## Artifacts

- [Draft paper](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Reference merge](checks/motifs.py) and [independent finite checks](checks/verify.py)
- [Draft Lean definitions](lean/MotifBundles/Defs.lean) and [statements](lean/MotifBundles/Main.lean)
- [Palomar source archive](submission/palomar-submission.tar.gz) and [checksum](submission/SHA256SUMS)

The Lean toolchain is pinned to `leanprover/lean4:v4.37.0-rc1` and Mathlib
to `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. All eight theorem proofs
have an explicit `sorry`. Lean and Comparator runs are deferred.

Amarendran R. Subramanian, Jan Weyer-Menkhoff, Michael Kaufmann and Burkhard
Morgenstern posed the question. The-Anh Vu-Le directed the research.
OpenAI Codex developed the algorithm, proofs, executable checks and Lean
draft.
