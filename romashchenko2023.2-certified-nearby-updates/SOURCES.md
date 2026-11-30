# Source and novelty audit

Audit date: November 29, 2026 (America/Chicago).
Question: `romashchenko2023.2`.

## Exact original task

N. Romashchenko, B. Linard, E. Rivals and F. Pardi, *Computing Phylo-k-Mers*,
IEEE/ACM TCBB 20(5), 2889–2897 (2023),
[DOI](https://doi.org/10.1109/TCBB.2023.3278049).
The catalogue points to Section V, p. 2896. The inspected
[author preprint](https://arxiv.org/pdf/2209.09242), Section 5, p. 12,
proposes updating a node's phylo-k-mer list as its probability matrix changes,
using the anticipated proximity of matrices from nearby tree locations.

The output is the strict-threshold list of full words, with their maximum
probability over windows. The input matrices are stochastic by column.
The present algorithm preserves this exact objective, including zeros and
ties. It adds an explicitly retained occurrence/frontier index at the anchor;
it does not infer that state from an aggregate maximum score alone.

## Primary literature checked

- [EPIK/IPK (2023)](https://doi.org/10.1093/bioinformatics/btad692),
  [open full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC10701097/),
  presents efficient database generation, filtering and placement. Its
  described pipeline does not provide the nearby-matrix update sought here.
- Barton, Kociumaka, Liu, Pissis and Radoszewski,
  [*Indexing weighted sequences: Neat and efficient*](https://doi.org/10.1016/j.ic.2019.104462),
  Information and Computation 270:104462 (2020), with
  [author manuscript](https://ir.cwi.nl/pub/28857/28857.pdf), constructs a
  static weighted-sequence index for occurrence queries. Its discussion of
  dynamic property indexing was followed up rather than assumed to solve
  probability-matrix updates.
- Kopelowitz,
  [*The property suffix tree with dynamic properties*](https://doi.org/10.1016/j.tcs.2016.02.033),
  Theoretical Computer Science 638:44–51 (2016), updates marked intervals
  in a fixed text. This is a different update object. The publisher's
  abstract and bibliographic record were checked; a separately linked PDF
  endpoint was inaccessible, so full-paper inspection is not claimed.
- The original paper's discussion of PSSM enumeration credits previous
  prefix branch-and-bound approaches. Those general techniques, finite
  maximum dynamic programming and likelihood-ratio inequalities are not
  claimed as new general discoveries.

## Implementation checked

[IPK](https://github.com/phylo42/IPK), inspected commit
`84b65e92abe67b3bbaf04cca32af41d29f25e224`:

- [`ipk/src/db_builder.cpp`](https://github.com/phylo42/IPK/blob/84b65e92abe67b3bbaf04cca32af41d29f25e224/ipk/src/db_builder.cpp):
  `explore_group` iterates node matrices and windows, runs `DCLA` for each,
  hashes the resulting words and clears each node matrix afterward.
  No old-node positive-list/frontier update appears in this inspected path.
- [`ipk/src/pk_compute.cpp`](https://github.com/phylo42/IPK/blob/84b65e92abe67b3bbaf04cca32af41d29f25e224/ipk/src/pk_compute.cpp):
  `DCLA::DC` performs ordinary divide-and-conquer; `DCCW` shares lists between
  windows, not between nearby tree-node probability matrices.
- [`CHANGELOG.txt`](https://github.com/phylo42/IPK/blob/84b65e92abe67b3bbaf04cca32af41d29f25e224/CHANGELOG.txt):
  entries through v0.5.1 describe chaining, filtering, serialization and
  memory changes, without the requested nearby-node updater.

## Search scope and prior repository exclusion

Both available search engines were used. Queries included exact title with
`update probability matrices`, `"phylo-k-mers" "nearby"`,
`"phylo-k-mers" incremental update nodes`, `"phylo-k-mers" "update"`,
`"phylo-k-mers" "probability matrices"`, `"weighted strings" "dynamic" indexing`,
`"weighted sequence" "updates" "probabilities"`,
`"position weight matrices" "incremental" enumeration`, and
`"position weight matrix" "update" "enumeration"`.
The relevant primary papers, related dynamic-indexing distinction and author
implementation were inspected. No prior solution of this exact target was
located. This scoped negative search is not an exhaustive novelty certificate.

The root audit refreshed 440 remote heads at base
`0960bcc7ac47dc7e28b8be676aaefecac5665507` and inspected 13,060 historical text
blobs. Exact all-state PR search for `romashchenko2023.2` returned no previous
attempt. Matches from the earlier three packages in this research session
and background App-SpaM citations were separated from prior work on this
question. `romashchenko2023.1` concerned overlapping windows of one matrix;
it is a distinct question, and this directory does not repackage that result.
Machine-readable audit details are provided by the parent research session.

## What is claimed and what is open

The claimed computational result is an exact reusable-anchor update with
certified pruning, explicit zero-support handling and an entrant-sensitive
finite search bound. The perturbation construction rules out a universal
small explicit update based solely on matrix proximity.

No novelty claim is made for general branch-and-bound or scalar product
bounds. No universal performance gain, low-memory guarantee, optimal anchor
selection, tree-wide dynamic re-anchoring algorithm, or biological benchmark
is established. Those are practical follow-up questions, not silently assumed
parts of the proof.
