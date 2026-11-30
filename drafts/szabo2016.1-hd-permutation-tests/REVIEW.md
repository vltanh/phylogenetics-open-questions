# Independent agent review

Review completed: 29 November 2026 (America/Chicago). This is AI-agent review, not human peer review or
Lean kernel checking. The final status is **Partial; source-reviewed and
uncompiled**.

## Research and model review

Separate agents read the source question and its Miklós–Zádori precursor,
checked the biological meaning of one motif-bearing row, and audited current
repository paths and prior attempts. Existing Darling, MACSE and parked MSLC
work was excluded. The record does not claim exhaustive historical novelty.

The model review identified a material scope issue: a fixed ancestral word and
neutral mutations do not justify unrestricted column exchangeability. The
paper now states the actual symmetry null and proves a sufficient known-class
product-law case, including known ancestor/rate strata. The original thesis's
literal process can fix a total number of uniformly placed mutations, which
need not factor over sites. No claim that the product-law proposition covers
every such process is made.

The statistic detects HD after deleting alignment gaps, rather than treating
adjacent alignment columns as adjacent protein residues. Shared permutations
preserve dependence across taxa. Scanning uses prevalence or centered
prevalence and a nonempty supplied family; maximum raw subtree count would
always select the root. Claims concern global-null calibration. More general
data-dependent selection requires rerunning the complete selection procedure
within the statistic.

## Mathematical and formal-source review

Two agents independently checked the literal arc-row reduction and found the
exact primary #P-hardness source: Bosboom et al. (2020), Theorem 3.2, which
explicitly includes Hamiltonian paths without specified endpoints. The
hardness theorem is carefully limited to a supplied threshold. It does not
claim that an observed-score threshold can be forced to the Hamiltonian value
without already knowing a path.

Review strengthened the formal interfaces in two places. First, the exact and
Monte Carlo tests now derive rejection-mass symmetry from actual invariant
finite laws and explicit outcome bijections. Second, the grouped recurrence
is now connected to actual duplicate-free lists and ordinary list
permutations, with a proved stratum-factorial denominator. Neither core bridge
is hidden as an assumption. The row fold is also proved to match the literal
degapped HD predicate.

The automaton, recurrence, ordered-label bridge, denominator induction,
finite-group action/rebase argument, and graph encoder received independent
source review. Reviewers inspected the referenced APIs in the exact pinned
Mathlib revision `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. They found no remaining
concrete mathematical or API defect. This does **not** establish that the
complete files elaborate: elaborator behavior, tactic completion, and kernel
acceptance remain untested.

The independent Challenge definitions and Solution interfaces were also
reviewed. The last two added exported witnesses, `finishOrder_column_apply`
and `upperRank_positive`, expose already-reviewed source results. Synchronization
checks regenerate and compare all 27 target interfaces. The only deliberate
proof placeholders are in the Challenge, as required by its role.

## Executable and artifact review

An independent implementation agent wrote the gap-aware mixed-radix algorithm,
fixed-stratum shuffles and exhaustive check suite. Its oracle reconstructs
literal shuffled strings and removes gaps independently. Marginal probabilities
use the one-row dynamic program; an inclusion–exclusion implementation is used
only as an additional check oracle. Exact integer counts, duplicate columns,
ties, fixed-B sampling, scan modes and state-budget failure were exercised.

The coordinating agent rendered the final six-page paper twice and visually
reviewed every page. There were no reported LaTeX warnings or overfull boxes.
The metadata, archive integrity, proof-source hygiene and theorem-interface
synchronization are checked separately by the reproducible scripts.

## Remaining review needed

A specialist should assess novelty of the problem-specific counting result,
the usefulness and power of the stated conditional null, and relevance to the
original full search pipeline. A Lean reviewer should compile the pinned
project and run the provided axiom audit and Comparator configuration.
No external Palomar submission or acceptance is claimed.
