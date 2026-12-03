# Source and prior work

Liu and Warnow’s [Weighted ASTRID, 2023](https://doi.org/10.1186/s13015-023-00230-6)
defines the pairwise deletion average in the ASTRID method on pp. 3–4,
the two edge weightings on p. 4, the serial (O(kn^2)) bound and previous
leaf-rooted walks in Theorem 2 and its discussion on pp. 4–5, and the
parallelization question in the conclusion on p. 18. Experiment 1
chooses a per-locus maximum path distance for normalization. The
appendix gives the `-m n-length` flag.

The software contains an earlier solution to the general idea of using
multiple threads. A May 2022 [commit](https://github.com/RuneBlaze/internode/commit/7fe3833240e375f05203fef37953599a65d82742)
introduced gene-wise parallelism. The [July 2022 release](https://github.com/RuneBlaze/internode/releases/tag/v0.0.7-snapshot)
exposes the thread flag. The paper-linked
[March 2023 revision](https://github.com/RuneBlaze/internode/blob/3791b7e344869f3beb9f11e3d588e5e4eff788ba/src/internode.rs#L56-L84)
and [later main revision](https://github.com/RuneBlaze/internode/blob/a467e9ab242075aa47b00c2939e02363cf19d777/src/internode.rs#L56-L84)
use full worker-local matrices and a serial merge. Their multi-thread
normalized-length mode skips the per-locus normalization done by the
single-thread path. The manuscript proves the consequence with an
explicit two-locus input, based on the two dispatched code paths.
The upstream work started before the journal article appeared.

The original contribution here is shared-output parallelism with
bounded memory and a scheduling bound that scales even with too few
loci to populate the upstream gene chunks, or with arbitrary missing
taxa. The fixed-order intact-row implementation uses the serial
leaf-rooted traversal and the work bound applies to all three
weightings in the paper. The general sharded arithmetic proof uses
associativity of additions over the reals. The matrix oracle checks the
intact-row floating-point implementation and the small scheduling
checker exercises the ordered index and group boundaries separately.

The catalogue, open and closed PR title and head listings, historical
PR-to-question map and primary literature were searched for
`liu2023-weighted.8`, weighted ASTRID, and parallel internode distance
matrices. The source above supplies a concrete predecessor.
No earlier catalogue answer or PR was found for this ID as of
3 December 2026.
