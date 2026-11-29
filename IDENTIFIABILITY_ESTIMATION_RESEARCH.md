# Identifiability and estimation: research selection and scope

Date: 2026-11-29. Starting revision: `0960bcc7ac47dc7e28b8be676aaefecac5665507`.

The requested `random-notes/questions.tsv` and Fischer reference directory are
now at the root of this repository. This work follows that current layout.
The selection used the original articles, the current catalogue, and open pull
requests, rather than treating every `open` row as an unoccupied research task.

## Selected questions

| Priority | Question | Reason for selection | Result boundary |
| --- | --- | --- | --- |
| 1 | `kaehler2017.1`, advancing `.6` | A precise exceptional-set question with a constructive algebraic route and consequences for parameter estimation. | Strictly positive, invertible, discrete-time, two-taxon strand-symmetric models, with preservation after arbitrary fixed descendant channels. Full network/tree recovery and continuous-time embeddability are separate questions. |
| 2 | `francis2018-identifiability.3` | The authors explicitly ask for distinct recombination-switching probabilities. A finite-block observation test can replace a common-rate asymptotic argument. | A known finite separating emission library, full-support initialization, and an explicit small total switching budget. Arbitrary switching rates and recovery of the switching probabilities remain open. |
| 3 | `durden2019.3` | A decisive negative result is possible: positive-interior images of distinct quartet topologies can overlap on an open set. This directly limits inference from the specified summary statistics. | The exact model certificate is for `k = 2`. It concerns six expected pairwise distances, not the full distribution of sequences or counts. The all-`k` extension is a recorded continuation, not an established result here. |

Each question has a separate directory with a manuscript, a Lean source draft,
independent checks, and Palomar challenge/solution material. The catalogue records
the scope as partial. No external submission or author endorsement is claimed.

## Older candidates examined and parked

### Kruskal (1977), questions `.3` and `.4`

The [original scan](https://three-mode.leidenuniv.nl/pdf/k/kruskal19771984laa.pdf),
printed pages 109-110 (PDF page index 8), distinguishes tensor rank from arithmetic
straight-line complexity, called `length`. A tensor-rank substitution argument
would therefore not prove question `.3`. Its arithmetic-complexity version is
parked; no solution is claimed.

The displayed conjecture behind `.4` has only `0 <= M <= I` in its stated
hypotheses and explicitly omits a nondegeneracy assumption. Taken literally,
it is false under zero padding: the zero tensor with `I > M` has zero complexity
before and after projection, while the right side contains the positive term
`I-M`. A nonzero single-product example padded to three output slices likewise
has complexity one, while `M=1` allows a full-row-rank projection onto a zero
slice and the stated lower bound would be two. This is a defect in the literal
source statement, not a new identifiability or tensor-rank theorem. It is not
packaged as a research breakthrough or used to mark the catalogue solved.

### Existing identifiability work

[PR 16](https://github.com/vltanh/phylogenetics-open-questions/pull/16) already
develops the five-taxon filtered-model question `allman2010.3`, arbitrary-degree
network distances, and the six-taxon split-root exception.
[PR 10](https://github.com/vltanh/phylogenetics-open-questions/pull/10) contains
earlier work on filtered fibres. The current main branch also contains covarion
and rate-calibration packages. These are not repackaged as new results here.

The GM+I invariant-generation problem `allman2008.1` was checked against the
[original article](https://jarhodesuaf.github.io/papers/GMI.pdf), Conjecture 10.
The source already computes the four- and five-taxon binary cases; simply
redoing either calculation would not advance its arbitrary-tree conjecture.
The general elimination/ideal-generation problem was not selected for this round.

## Verification policy for this revision

The user requested a reviewed Lean draft without requiring compilation. Accordingly:

- Mathematical arguments and the correspondence between manuscripts and theorem
  statements are reviewed at source level.
- Independent exact arithmetic checks are run where supplied. Numerical examples
  illustrate the results and do not replace proofs.
- Lean, Lake, kernel axiom audits, and the Palomar comparator are not run.
  Reproduction commands and pinned dependencies are provided for that next step.
- Library and Solution sources contain no proof placeholders or custom axioms.
  Challenge placeholders are intentional submission targets and are kept separate.
- Source-level review does not establish that a Lean file elaborates or passes its
  kernel. No successful compilation, comparator acceptance, or external review is
  represented by the metadata.

The research packages disclose the use of GPT-6 Astra Pro / OpenAI Codex. Primary
sources are credited for previously known results and for any model bridge not
mechanized in this revision. The manuscripts restrict their numbered new claims
to the scope of their matching Lean declarations.

## Completed review and checks

Three research agents developed the questions in parallel. Each package then
received a separate agent's mathematical and source review, followed by integration
review. Review corrections included making the involution witness explicit in
the strand-symmetric statement and separating the singleton emission library
from the positive-site RM experiment.

| Package | Independent checks completed | Submission targets | PDF |
| --- | --- | --- | --- |
| [Strand-symmetric fibres](kaehler2017.1-strand-symmetric-fibres/) | 256 root vectors; 576 exact alternatives; 576 descendant-channel comparisons; two symbolic identities | 7 | 5 pages |
| [Independent switching](francis2018-identifiability.3-independent-switching/) | 9 target checks on an actual RM network; 300 finite-library target checks; 101 cumulative-XOR histories | 9 | 6 pages |
| [Quartet k-mer overlap](durden2019.3-quartet-kmer-overlap/) | 72 Jacobian entries; four inverse products; two direction products; determinants and strict inward inequalities, all exact | 7 | 4 pages |

All 23 Challenge/Solution target signatures agree at source level. Their
canonical definition modules are separate from the proof modules. Source scans
found no proof placeholders or custom axiom declarations in the proof libraries
or Solutions; deliberate Challenge goals are excluded from that statement.
All three metadata files validate against the published `formalization.yaml`
v0.4 JSON schema. All manuscripts were compiled with pdfLaTeX, rendered, and
visually inspected. These document and source checks do not constitute Lean
elaboration, kernel verification, or Palomar acceptance.

The four affected catalogue rows are marked `partial`; no entire catalogue
question is marked solved. The all-`k` continuation is explicitly unclaimed.
