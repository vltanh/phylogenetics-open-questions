# `rappas.2` — Exact bounded-edit phylo-k-mer lookup

A draft answer gives an exact sparse lookup algorithm for a Viterbi edit-channel score on phylo-k-mer tables. It covers substitutions, insertions and deletions, accepts reference profiles extracted along known gap skips, and uses shorter or longer reference words when the query edit changes length. A floor on branch scores bounds the required inverse-edit neighborhood. Branch scores also satisfy a read-edit stability bound with a sufficient margin for an unchanged winner.

The result concerns the stated score model. Reference preprocessing, channel estimation, empirical placement accuracy on gappy alignments, and implementation in an existing placer remain open. The watch point at threshold equality is strict. A posting whose original score is equal to the floor, or whose edit factor can bring a unit score only to the floor, can be skipped.

| Deliverable | Status |
| --- | --- |
| [Manuscript](docs/paper.pdf) and [TeX](docs/paper.tex) | Two theorems and a synthetic example. An independent Codex agent checked the path weights, floor pruning, key count, and window-pairing argument. |
| [Exact-rational implementation](checks/edit_lookup.py) | Inverse traces, sparse postings, and fixed-window branch score products. |
| [Verification](checks/verify.py) and [recorded results](checks/results.json) | 1,440 branch comparisons with an independent unrestricted dynamic program, 17,440 single-edit branch comparisons, and the gap example. |
| [Lean draft](lean/EditLookup/Main.lean) | Ten theorem statements with explicit proof holes. Lean, Comparator and NanoDa execution are deferred. |
| [Standalone Palomar source](submission.zip) | Independent Challenge and Solution drafts, Comparator config, metadata, pinned dependencies, and license. |

Run `python checks/verify.py` from the package directory. The lookup checks include zero edit weights, strict threshold equality, words of unequal lengths, and query widths 1 through 4. The read perturbation checks exhaust binary reads of lengths 0 through 6 with those widths. Each substitution and insertion at every cut is checked, including insertion at either end, empty reads, and crossing the first complete window. The symmetric bound also checks the reverse deletion of each insertion. The synthetic four-letter example has radius one, probes 66 distinct keys for its particular repeated query, and satisfies the bound of 85.

The Lean targets express the trace model, sparse-lookup equality, inverse scan characterization, key and length bounds, read stability and concrete example. The running-time estimate is in the paper's symbol-operation model. The Lean draft does not include a runtime model or a refinement proof for the Python implementation. Proof holes are counted in the Palomar metadata. The package is prepared for local verification and carries no Palomar submission claim.

[Source and related-work audit](docs/SOURCES.md) · [Contributor credit](docs/CREDITS.md)
