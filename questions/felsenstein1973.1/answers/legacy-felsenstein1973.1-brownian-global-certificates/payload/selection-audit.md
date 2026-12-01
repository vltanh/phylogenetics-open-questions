# Maximum-likelihood question selection and repository audit

Audit date: 2026-11-29 (America/Chicago).
Repository baseline: `0960bcc7ac47dc7e28b8be676aaefecac5665507`.

## Scope and priority

The exact catalogue family `Maximum likelihood` contains 234 rows, of which 120 are
labelled theoretical. The initial scan covered these 120 rows, keeping this task
separate from the network-likelihood, full species-tree-likelihood, and statistical
consistency families. Detailed primary-source reading focused on the selected
questions and the oldest plausible exclusions below.

| Priority | Question | Reason to pursue | Scope to keep explicit |
| --- | --- | --- | --- |
| 1 | `wang2007-global.1` (2007) | An exact implementable improvement to the original super-quartet procedure, preserving its decisions rather than changing its statistical heuristic. | Counts score-oracle calls and aggregate arithmetic; the cost of optimizing a single likelihood remains separate. |
| 2 | `chor2005.1` (2005) | A direct quantitative hardness question, with stronger published graph gaps available to audit and transfer. | The original modified log-likelihood and ordinary negative log-likelihood require separate approximation arguments. |
| 3 | `felsenstein1973.1` (1973) | The oldest question; global certificates can advance the arbitrary-sample problem after crediting the solved one-sample case. | A certificate or an exactness test on an input class is a partial answer to unrestricted reliable global search. |

All three directions were investigated concurrently. This ordering reflects the
immediate utility and completeness of the proposed contribution, not a claim that
the more general Brownian search problem is solved.

## Repository checks

The audit inspected the current main tree, filename history from the full main
history, and all 286 existing pull requests returned by the all-state paginated
GitHub API. The fourth page was empty. Titles and full PR descriptions were
searched for exact question IDs and related terminology. The remote branch-name
inventory contained 311 branches; the selected question names and close topic
terms were checked there too.

No existing directory or PR attempt at any of the three selected questions was
located. The following tempting alternatives were excluded because they already
have repository work, even where main still lacks the directory:

| Excluded question | Existing work |
| --- | --- |
| `fastdnaml.1` | [PR 26](https://github.com/vltanh/phylogenetics-open-questions/pull/26): Newton optimization counterexample and related gene-tree packages. |
| `lemmon2002.2` | [PR 157](https://github.com/vltanh/phylogenetics-open-questions/pull/157): exact consensus-pruning posterior counterexample. |
| `chor2005.5` | [PR 168](https://github.com/vltanh/phylogenetics-open-questions/pull/168): fixed-pattern FPTAS for fixed-tree likelihood. The essentially repeated small-ML questions `chor2006.3` and `lemmon2002.1` were also avoided. |
| `holder2011.2` | [PR 150](https://github.com/vltanh/phylogenetics-open-questions/pull/150): unrealizable unique MAP and exact realizability gap. |

[PR 263](https://github.com/vltanh/phylogenetics-open-questions/pull/263), about
`roychoudhury2015.1`, was inspected as nearby Gaussian work. Its target is
consistency without a determinant floor, whereas the selected Felsenstein
question concerns finite-data global optimization certificates. No claim of a
new generic Gaussian log-determinant inequality is made here.

These checks establish what was found in the inspected repository material.
They are not an assertion that every unpublished branch file or every external
publication has been exhaustively classified.

## Older directions with published answers

The following entries are poor choices for a new open-problem claim:

- `felsenstein1981.1`: site-rate heterogeneity is an established likelihood
  modelling direction. [Yang (1994)](https://doi.org/10.1007/BF00160154)
  provides discrete-gamma categories. The
  [PROTML authors' documentation](https://csbf.stanford.edu/phylip/protml.html)
  also records DNAML's user-specified relative rates for categories of sites.
  This is credited as prior work, without claiming that every implementation
  or convergence issue is settled.
- `felsenstein1981.3`: amino-acid maximum likelihood was developed by
  [Kishino, Miyata and Hasegawa (1990)](https://doi.org/10.1007/BF02109483)
  and implemented in PROTML; the authors' documentation above describes the
  model and software directly.
- `molphy.1`: lineage-dependent composition has established nonhomogeneous
  likelihood models, including
  [Galtier and Gouy (1998)](https://doi.org/10.1093/oxfordjournals.molbev.a025991).
  This excludes a claim that nonstationary likelihood inference itself is new.
- `felsenstein1981.2`: clock-constrained likelihood algorithms already exist;
  [Rambaut (2000)](https://doi.org/10.1093/bioinformatics/16.4.395)
  handles a more general dated-tip setting. Algorithm availability is not a
  guarantee of finding a global optimum from every starting point.
- `felsenstein1973.1`, one sample: the exact fixed-tree and all-topology
  one-sample results are already given by
  [Truell et al.](https://arxiv.org/abs/2112.00816). The present package must
  credit this solution and distinguish its arbitrary-sample certificate.
- Small fixed-tree likelihood also has an external
  [2026 preprint](https://arxiv.org/abs/2611.15784) giving a CFN approximation
  scheme and limits on fully polynomial approximation. It was considered
  along with PR 168 before excluding that direction.

## Literature standard and verification status

Each question's own source audit identifies the primary papers used, the exact
result inherited from them, and the extension or remaining gap. A consequence of
published results is labelled as such. An inaccessible full text is not treated
as evidence that it lacks a related result.

The packages follow `fischer2025-perfect.3-fixing-taxon-extremum` for their
manuscript, Lean project, independent Challenge/Solution, comparator, metadata,
and reproduction layout. The requested Lean work is a source-reviewed draft.
Lean compilation, kernel checking, Comparator, and NanoDa were not run; those
steps are provided for later verification. Preparing a package is not submitting
it to Palomar.
