# Sequence-alignment research priorities

This batch addresses three theoretical entries from `questions.tsv`, in separate question directories. The catalogue is now at repository root; the request's `random-notes/` path refers to the earlier layout.

## Order and selection

| Priority | Catalogue entry | Reason to pursue | Precise scope of the draft result |
|---|---|---|---|
| 1 | `ukkonen1985.1` | An old characterization question with a sharp obstruction and an algorithmic consequence. | An exact all-strings criterion for insertion, deletion, substitution, and directed pair-dependent adjacent swaps, with uniform nonnegative ordinary costs and an alphabet containing at least three letters. |
| 2 | `kobayashi1998.2` | Improve an existing bound without solving higher-dimensional projections. | Metric and hypermetric constraints strengthen projection relaxations; exact examples separate both levels. Rational dual certificates and finite maxima preserve consistency. |
| 3 | `sate-ii.1` | A tractable model family within the unresolved GTR question. | Topology-independent likelihood-alignment bounds for every finite-state equal-input/F81 model, including shared stationary-distribution optimization and alignments without all-gap columns. |

The first result settles a complete parameter class. The second provides a reusable bound refinement and finite, checkable certificates. The third resolves a substantial model subclass. None is presented as a solution of the unrestricted original question.

## Established work that changes the priority

- Carrillo and Lipman's 1988 request for higher-dimensional projection bounds (`carrillo1988.1`) was subsequently addressed by [Kobayashi and Imai (1998)](https://doi.org/10.11234/gi1990.9.120). Re-deriving the basic generalization would not be a new result.
- Arbitrary overlapping pattern bounds and their cost-partitioning LP are already developed in [Skjelnes, Gnad and Seipp (2024)](https://mrlab.ai/papers/skjelnes-et-al-ecai2024.pdf). The present bound package adds compatibility information satisfied by actual alignment columns.
- The familiar distinction between unrestricted Damerau–Levenshtein distance and optimal string alignment is established literature; the `CA` to `ABC` example is not claimed as new. The edit package credits [Zhao and Sahni (2019)](https://doi.org/10.1186/s12859-019-2819-0) and separates that counterexample from the proposed full cost characterization.
- Hypermetric inequalities are classical cut-metric mathematics. The bound package credits [Deza and Laurent (1992)](https://www.fq.math.ca/Scanned/30-1/deza.pdf). The alignment-specific separation examples and certificate integration are the contribution under study.

The literature review supports these distinctions but does not establish exhaustive historical priority for the new statements. Human specialist review remains desirable before making a publication priority claim.

## Boundaries and next directions

For Ukkonen's question, arbitrary editing operations, nonuniform substitution costs, and a sharp binary-alphabet characterization remain outside the result. The third distinct letter is used essentially by the separating witness.

For the A* question, the examples establish strict bound improvements, not a general speedup on biological datasets. Practical certificate selection, sparse triangle or pentagon separation, and runtime benchmarks remain to be investigated. Fixed certificate portfolios have a proved consistency guarantee.

For SATé-II, general GTR and K2P remain unresolved. The F81 proof uses the equal-input copy/reset representation. It does not assume that a counterexample to one column-splitting argument settles the full optimization problem. The manuscript distinguishes the closed branch-parameter interval from strictly positive branch lengths.

## Verification and delivery

The manuscripts, Lean projects, independent finite checks, and Palomar Challenge/Solution metadata are kept together in the three directories. At research revision `172b0b7353427e11a102755b0440ddfcbf6d51c5`, [all three CI jobs passed](https://github.com/vltanh/phylogenetics-open-questions/actions/runs/46273349293): complete builds, 49 audited declarations using only the standard axioms, all 28 Challenge/Solution targets, and Lean default, NanoDa, and con-ron kernel checks. Each package records its detailed verification scope. Intentional Challenge placeholders are separate from the proved Solution modules.

The existing monorepo contains unrelated older Lean files that do not satisfy Palomar's current whole-repository module-header rule. The exporter `.github/scripts/export_alignment_package.py` therefore prepares an isolated source snapshot for each question, retaining the `docs/` and `lean/` layout and the root Apache licence. Submission uses that snapshot's full commit SHA, selected project `lean`, and explicit Comparator and metadata paths. Preparing a package does not register it with Palomar.

Each question's `SUBMISSION.json` records the immutable isolated revision, download URL, selected project, metadata paths, and successful independent verification run. The catalogue retains `partial` for all three original research questions; this distinguishes the proved results from their broader open remainders.
