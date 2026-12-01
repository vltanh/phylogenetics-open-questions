# Source, model and verification audit

Reviewed on 1 December 2026. The result remains **Claimed**, an unpublished
mathematical answer to `gramm2003-consensus.18`. No complete published answer to
that parameterized question was verified in the limited literature search.

The [source thesis, Section 7.1 and Section 7.5(2)](https://d-nb.info/973911271/34)
uses signed linear orderings with a common set of distinct markers and fixed
unsigned start/end symbols. It asks for fixed-parameter tractability of reversal
median with the sum of distances as parameter. The paper uses precisely that
model on the internal marker word. The adjacent question about different marker
sets or duplicate genes is a separate problem.

The mathematical review checked the complete FPT argument. Common extremity
adjacencies form disjoint runs in the reference word; following their forced
neighbors recovers each run in either reference or signed reverse orientation
in every input. Projection retains one physical marker per run. Signed block
expansion recovers every input. Both maps transport each reversal to one reversal
or an empty move, so restriction and expansion give both inequalities between
optima. Reversal paths preserve the absolute marker multiset. Hence the more
general Lean word formulation applies to valid signed permutations without
introducing invalid candidate medians; disjoint strip expansion also preserves
validity.

A reversal can destroy only its two interval boundaries. Any reference adjacency
missing from the common intersection is either absent in a feasible center or
lost on a path from that center to another input. This charges all missing
reference adjacencies to at most twice the total budget, giving `r ≤ 2d+1`.
Alternating single-marker sign changes attain this strip count and have distance
exactly `d` by the same lower bound and the explicit `d`-move path. Sharpness
concerns the stated internal-strip contraction.

Enumeration of the `2^r r!` reduced signed permutations gives an exact FPT
algorithm. Its BFS implementation is self-contained. The conventional polynomial
kernel and shorter script encoding additionally use the published polynomial
pairwise signed-distance algorithm: when `k>d`, every feasible center occurs in
the input, and otherwise `k≤d`. Metric averaging finds a reference input with
at most `2d` total distance to the profile; shortest reversal scripts therefore
use `O((d+1) log(d+2))` bits. The construction and runtime are paper proofs.

[Moret et al. (2001)](https://www.cs.unm.edu/~moret/psb01.pdf) already describe
common-adjacency condensation, its preservation of inversion distance and
labeling, and its use inside median subproblems. That technique is credited.
[Bader et al. (2001)](https://davidbader.net/publication/2001-bm-ya/2001-bm-ya.pdf)
provide the pairwise signed-distance algorithm used by the polynomial
preprocessing arguments. [Cunha et al. (2024)](https://doi.org/10.1186/s13015-024-00269-z)
cover five other permutation metrics; their theorem is not presented as a
published solution to this signed-reversal question. No priority claim is
established by the limited search.

The complete pinned build and all eight selected target axiom audits passed in
batch 3852. Comparator accepted all eight targets under both NanoDa and Lean.
The corrected shipped dependency audit paired module names with their own data
and checked 120 library declarations; only `propext`, `Classical.choice` and
`Quot.sound` occur. The only source repair was in this audit traversal. All 26
original public theorem signatures and all four mathematical source files are
byte-identical to PR head `b5394bb8a736a3f89d5169c6c0f15b281ec98a3f`.

Independent exact checks compared unrestricted and condensed optima, returned
medians and budget decisions on 1,291 profiles, including repeated inputs and
end reversals. They also checked contracted lengths on 50 sharpness-family
instances. These checks corroborate the proofs and do not certify a polynomial
runtime for the BFS implementation.

The formal boundary is explicit: Lean checks the reversal maps, conditional
input-recovering retraction, adjacency loss, reference loss, large-profile
criterion and sufficient medoid budget. Construction of maximal strips on
permutations, sharpness, enumeration complexity, conventional kernelization and
script encoding are proved mathematically in the paper. No axiom replaces these
algorithmic components. There is no external human peer review or Palomar
submission. Machine receipts are in `checks/target-fidelity.json` and
`checks/kernel-verification.json`.
