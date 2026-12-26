# Selection and prior-work audit

Research date: 29 November 2026 (America/Chicago).

## Selected question

`jones2021.2`, from the theoretical questions in **Discrete tree-space metrics
and network geometry**, asks for an explicit FPT algorithm for maximum
parsimony distance that does not perform kernelization, for example a dynamic
program over an appropriate decomposition. The exact catalogue row is preserved
in `source-question.tsv`.

The baseline checkout was
`0960bcc7ac47dc7e28b8be676aaefecac5665507`. The initial audit read all 229
theoretical rows in this family, searched all fetched branch histories and file
paths, and searched the titles and full descriptions of all 286 then-existing
open and closed pull requests. The selected identifier and its proposed
response-profile algorithm had no prior question directory or matching PR in
that audit. A separate workspace search checked unpublished work. That search
excluded a concurrent `robinson1981.1` attempt from selection.

## Why this question

The older untouched NNI counting problem was the first research priority. This
question was pursued independently because its request is specific and admits a
concrete constructive answer: an explicit finite response table, transitions,
an exact evaluator and a maximizing character. It is not a new proof that the
distance is FPT. The parameter guarantee uses the published bounds below.

## Primary literature and what it already proves

1. Jones, Kelk and Stougie, *Maximum parsimony distance on phylogenetic trees:
   A linear kernel and constant factor approximation algorithm*, JCSS 117
   (2021), 165–181, [DOI](https://doi.org/10.1016/j.jcss.2020.10.003).
   [Author manuscript](https://repository.tudelft.nl/file/File_c4c7ddfd-af4f-442b-b301-da464120753b?preview=1).
   Their FPT theorem, constant-factor comparison with TBR distance, and
   display-graph treewidth bound are established results. Section 5 explicitly
   requests an explicit algorithm without applying a kernel reduction. Their
   Theorem 5 gives `d_TBR <= 1120 d_MP`; Theorem 6 gives
   `tw(D) <= 1120 d_MP + 2`.
2. Kelk, Fischer, Moulton and Wu, *Reduction rules for the maximum parsimony
   distance on phylogenetic trees*, TCS 646 (2016), 1–15,
   [DOI](https://doi.org/10.1016/j.tcs.2016.07.010),
   [author manuscript](https://ueaeprints.uea.ac.uk/id/eprint/59778/1/chain_2016_08_06.pdf).
   Their logical formulation and reduction-based methods precede the present
   explicit table algorithm. A Courcelle-based FPT implication is not a new
   contribution of this package.
3. Fischer, Kelk and Vazquez Alferez, *A strengthened bound on the number of
   states required to characterize maximum parsimony distance*, TCS 1080
   (2026), 116057, [DOI](https://doi.org/10.1016/j.tcs.2026.116057).
   For positive distance `k`, an optimal character with at most `2k` states
   exists. The full-distance parameter calibration credits this theorem.

The manuscript identifies the additional classical agreement-forest and
treewidth-construction subroutines it uses. They are not reimplemented or
reproved as new results here.

## Search scope and novelty boundary

Searches included the exact question identifier and paper title, maximum
parsimony distance with *explicit algorithm*, *dynamic programming*,
*treewidth*, *response*, and *profile*, and citations discussing the earlier
MSOL formulation. The inspected primary sources establish the older FPT and
treewidth results but do not supply the particular normalized-response
recurrence developed here. This is a documented targeted search, not an
exhaustive publication-priority certificate.

The proposed contribution is the explicit constructive algorithm for the
original unrooted binary-tree problem and the bounded-state/decomposition
variant. Generic ideas such as storing boundary responses, merging dominated
states and dynamic programming on tree decompositions are established
algorithmic techniques.

## Directions deliberately left open

The state bound can be very large. This package makes no claim of a better
worst-case runtime than existing kernel-based algorithms, a small approximation
factor, or practical superiority on large biological instances. Reducing the
number of retained response profiles, exploiting color symmetry, and comparing
against specialized exact solvers are future work.

The reference implementation gives the explicit core, witness recovery,
independently checked agreement-forest and elimination-order inputs, and an
exact unrestricted fallback. Its default min-fill order is a heuristic; the
theoretical FPT width guarantee requires a bounded-width decomposition from the
credited FPT subroutine.
