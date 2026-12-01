# Research selection and scope

Research date: 2026-11-29. Catalogue: [questions.tsv](https://github.com/vltanh/phylogenetics-open-questions/blob/main/questions.tsv). This note records selection decisions; it is not a claim that the catalogue's remaining rows are unsolved in the literature.

## Excluding previous attempts

The initial repository/history screen identified the following question IDs as previously attempted and excluded them from this run:

`allison1994.3`, `zhai2017.2`, `zhai2017.7`, `thatte2006.4`, `ukkonen1985.1`, `kobayashi1998.2`, `sate-ii.1`, `waterman1984.1`, `kececioglu1993.5`, `gusfield1993.1`, `akutsu2000.2`, `ravi1998.2`, `pevzner1992.2`, `corpet1988.1`, `gramm2003-consensus.27`.

An `open` status in the catalogue was not treated as evidence that no earlier repository attempt or later published work existed. The selected question IDs, `thorne1991.2` and `maiolo2018.1`, were assigned to different agents; no claim is made that their general mathematical ingredients are new.

## Priority and practical impact

The first age-based priority was `thorne1991.2`, concerning the convergence of an iterative TKF91 alignment method. It offered a concrete opportunity to connect the literal model to a finite feature bound, explicit tie handling, and a well-defined parameter fit. That work is a separate package.

The 2018 PIP question was selected in parallel for its potential algorithmic impact. In the [original paper's Discussion](https://link.springer.com/article/10.1186/s12859-018-2357-1), an empirically observed alignment-length profile motivates early stopping. A theorem deciding whether that observation supports a universal stopping rule, together with a usable replacement certificate, directly addresses the authors' intended optimization.

## Established literature and the proposed contribution

The Poisson indel process and its likelihood are established: [Bouchard-Côté and Jordan (2013)](https://pubmed.ncbi.nlm.nih.gov/23275296/) introduces the process, and [Maiolo et al. (2018)](https://link.springer.com/article/10.1186/s12859-018-2357-1) supplies the progressive alignment method and its factorial length term. The model, the original dynamic program, and generic dynamic-programming bounding techniques are not claimed as new.

The proposed result evaluates the exact maximum over ordinary alignments at every length for an explicit family. Its three-letter witness has an initial decrease followed by a higher, unique global maximum; the loss from stopping at that decrease is unbounded across strictly positive JC-PIP parameters. A longer family defeats every fixed patience length. Parameters can also preserve an arbitrary prescribed positive insertion/deletion-rate ratio. These are realizable model instances, rather than arbitrary column weights presented as PIP probabilities.

The family refutes a universal unimodality justification for first-decrease or fixed-patience stopping. It does not refute the reported empirical observations, and it does not refute uniqueness of a global maximum: the witness itself has a unique global maximizing length. The objective is a maximum over alignments of each length, not the sum of their probabilities.

The constructive counterpart is a suffix bound for every nonnegative set of alignment-column weights, together with a complete-frontier stopping certificate. This gives a safe condition for halting the length search. The non-strict version preserves an optimum; the strict version excludes omitted tied optima. It does not promise early termination or an improved worst-case complexity on every input. Targeted source searches found no matching explicit PIP family or this certificate in the screened literature; that is a bounded novelty assessment, not an exhaustive priority claim.

## Tracks stopped for throughput

The 1991 confidence-set question `thorne1991.5` was screened before extending it because later work already covers posterior credibility radii and DAG representations of alignment uncertainty. `chindelevitch2006.1` was timeboxed after the attempted binary-tree degree reduction failed to preserve the intended unit costs. Its LP fallback, `chindelevitch2006.2`, produced only exploratory small nonintegrality. No general hardness, approximation, or integrality-gap theorem was established for those tracks. [checkpoint.md](checkpoint.md) records the precise evidence and remaining obstacles.

## Review boundary

Independent source review checked the ordinary-path/matching bridge, exact profile, arbitrary-length family, positive JC-PIP realization, suffix and complete-frontier proofs, and relevant pinned Mathlib APIs. No Lean compilation or kernel verification was performed in this review. The package's proof audit and synchronization documents specify the submitted draft's exact status.
