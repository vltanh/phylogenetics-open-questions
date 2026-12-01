# Verification record

Research date: 29 November 2026. Mathematical and source review completed; Lean was not compiled.

## Independent mathematical checks

The finite probability, subsequence construction, existence and optimization proofs were reviewed by separate agents. The coordinating agent read the original source scope and the complete paper and independently checked the topology-flatness argument, nonuniform example and K80 matrix exponential. Review caught and corrected a preliminary modeling issue: final likelihood parameters depend on the **column occurrence index**, so repeated identical patterns may use different parameters. The finite optimum is now proved, not assumed by the global claim.

The original TIA pathology, existing equal-input/random-cluster representation, standard prefix-state SCS dynamic programming and binary-SCS hardness are credited. The weighted all-input objective and certificates are presented as a proposed advance after a bounded literature check.

## Executed checks

All commands below passed from the question directory:

| Command | Observed result |
| --- | --- |
| `python checks/verify.py` | 462 exact direct-pruning versus independent cut-mixture comparisons, with column bounds; 65 unrestricted alignment optimizations including all three quartet topologies; exhaustive nonuniform-length example; exact K80 spectral certificate. |
| `python checks/partition.py` | 7,329 exact iid-label sum, compatible-product and injectivity-equality cases, including gaps and unused components. |
| `python checks/combinatorics.py` | 7,381 expansion/gap-removal cases and 4,993 greedy common-word witnesses, with normalized positive, unnormalized positive and zero-entry letter weights. Includes row-order preservation, total-input length bound and normalized-weight bounded domination. |
| `python checks/solve.py checks/example.json` | `AACAA`, exact likelihood `81/1024`, 11 visited states out of the 16-state bound; realizing rows are `AAC` and `CAA`. |
| `python checks/source_check.py` | Forty exact target signatures and independent canonical definitions synchronized; twelve proof/Solution files contain no forbidden admission/axiom/unsafe tokens after nested-comment removal; metadata validates against the official v0.4 schema; toolchain and Mathlib SHA match pins. |
| `python checks/package.py --check` | Byte-for-byte deterministic archive and all per-file hashes agree. |

The unrestricted alignment checker permits every nonempty subset of current row heads in each column and obtains the column score by enumerating actual cuts. It therefore checks more than monotypic alignments or the solver's recurrence. The pruning comparison uses the transition matrix directly, independently of the finite component product formula. The K80 check diagonalizes the full rational generator before inserting its exact eigenvalue exponentials.

## Paper render

The six-page TeX manuscript was compiled with pdfLaTeX. Every page was visually inspected; no clipping, missing formulas, overlap or reference errors were found. A final typesetting adjustment kept the fourth reference with the rest of the bibliography. The final log has no LaTeX warning or overfull box. The refreshed six-page PDF was built and all pages inspected during integration; pinned Lean verification is recorded below.

## Formal review boundary

No `sorry`, `admit`, added `axiom`, `unsafe` proof or `native_decide` occurs in the proof library or Solution. Challenge contains exactly forty intentional theorem holes and no definition holes. The canonical concrete-definition inventory is hashed and checked independently; Comparator `definition_names` remains empty so those bodies may not be freely replaced.

Pinned Mathlib source APIs were inspected for the finite products, subsequences, bounded-list finiteness and maximum-image arguments. The library, actual finite definitions, site-indexed bridge and final theorem statements were cross-reviewed. The pinned full build passes. The enforcing `lean/scripts/Audit.lean` checks all 219 library/Solution declarations, including auxiliaries, and permits only `propext`, `Classical.choice` and `Quot.sound`. Comparator accepts all 40 original targets with NanoDa and Lean default kernels. All 75 original theorem statements and mathematical definition bodies match the immutable PR archive. Proof repairs supply notation/classical elaboration scopes, explicit summands and finite-sum API arguments, and set/Finset type annotations. The added observed-component membership bridge follows directly from its original definition. The manuscript proof routes and assumptions are preserved. Human mathematical and priority review remain pending.

The tree/random-cluster bridge, continuous-time endpoints and external complexity theorem are cited established background. The unnumbered K80 illustration uses the standard transition formula; its Lean target covers the exact scalar certificate, not a formal CTMC. The Python solver is not extracted or formally verified.

## Catalogue source and contribution scope

The complete original Denton–Wheeler article was read during integration. Its p. 525
potential-homology question is the literal catalogue question and remains unresolved.
The verified weighted-supersequence objective and exact hardness transfer address the
separate p. 519 computational uncertainty under the explicit equal-input/F81, missing-gap,
zero-edge model. The existing qualitative TIA pathology is prior work. No separate
catalogue ID exactly matches this computational result. This package therefore remains
a Partial contribution under `denton2012.3`, and the original PR remains open. No new
question or silent reassignment is made. The bounded literature review found no direct
published complete resolution of the new weighted theorem; historical priority remains
provisional. No external Palomar submission or human specialist endorsement is claimed.
