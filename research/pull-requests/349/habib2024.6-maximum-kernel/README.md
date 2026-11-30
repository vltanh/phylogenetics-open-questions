# Maximum terrace kernels: exact reduction and NP-completeness

**Catalogue question:** `habib2024.6`. **Result status: Claimed.**

The decision form of the maximum-size kernel problem is NP-complete, even for
complete binary gene-tree inputs that are guaranteed to admit a kernel with
at least four retained taxa per input. The reduction preserves the exact
minimum deletion cost and decodes every optimum. It works for every fixed
retention floor, not only four.

The problem is also **fixed-parameter tractable in total deleted occurrences**:
large instances reduce to one corrected rooted AST-LR call per possible
outgroup; if the number of taxa is at most the deletion budget plus three,
bounded-size enumeration suffices. The exact outgroup decision reduction is
proved in the Lean source; the published rooted algorithm is credited as an
external subroutine.

The related **rooted** AST-LR problem, its NP-hardness and later corrected
algorithms already appear in Chauve et al. (2017/2019) and Chen et al. (2020).
This package credits that prior work. Its contribution handles the unrooted
model and retained-taxon floor in the exact Habib et al. formulation.

## Result

For `k` rooted input trees on `n` taxa, attach the same rooted anchor tree on
`a = kn + q + 1` fresh labels to each input and forget the root. Any solution
losing fewer than `a` leaf occurrences has an anchor retained in **every**
input. Root the common unrooted tree there and restrict to the original taxa.
This yields a rooted solution with no larger loss. The converse retains all
anchors. The optimum rooted loss `m` therefore equals the optimum joined
loss, and maximum retained size is `k(n+a)-m`.

The formal proof uses actual hierarchy clusters, edge-split sides, intersection
restrictions and rooting away from a retained anchor. No tree-conversion or
reduction-correctness hypothesis is assumed. The standard tree representation,
binary refinement and the published source NP-hardness are explicitly identified
as background; Lean does not formalize a Turing-machine definition of NP.

## Files and verification

- `docs/paper.pdf`, `docs/paper.tex`: draft paper and precise source correspondence.
- `lean/MaximumKernel/`: source-reviewed proof draft with no admissions.
- `lean/palomar/MaximumKernel/`: independent Challenge/Solution and metadata.
- `kernel.py`: exact exhaustive reference solver and certificate validator.
- `checks/verify.py`, `checks/verification.json`: reproducible actual-tree checks.
- `docs/SOURCES.md`, `docs/AUDIT.md`: literature, repository, scope and review record.
- `SUBMISSION.md`, `submission.zip`: Palomar handoff and reproducible archive.

Run `python checks/verify.py` for the independent checks. They cover 34 profile
optima, 3,780 literal rootings and 337,080 agreement implications, as well as
tree enumeration through seven taxa, 1,630 common-outgroup budget checks
and corrupted-certificate rejection.
The solver is uncapped and exact, with exponential/factorial runtime; it is
not presented as a large-data implementation.

**Lean was not compiled.** Mathematical and source review, admission/interface
scans, executable checks, metadata validation, and PDF inspection are separate
from kernel verification. Comparator, NanoDa, external Palomar submission,
human peer review and publication-priority certification have not been performed.

## Credits and license

Prepared with OpenAI Codex assistance. Parallel agents wrote and
cross-reviewed the mathematics, sources and checks. Apache-2.0, as in the
repository. No external author endorsement is claimed.
