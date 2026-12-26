# General and specialized alignment: selection and attempt record

Research date: 2026-11-29. Catalogue base: commit
`0960bcc7ac47dc7e28b8be676aaefecac5665507` of
`vltanh/phylogenetics-open-questions`.

The catalogue contains 143 rows in **General and specialized alignment**, of
which 63 are labelled theoretical. Selection favored older questions with a
concrete mathematical model and a prospect of an algorithm or broad
characterization. Three research agents initially investigated different
problems; an agent whose complexity route stalled switched to independent
proof review.

## Priority and decisions

| Priority | Question | Decision and reason |
| --- | --- | --- |
| 1 | `darling2004.1` | Develop an exact endpoint compression for arbitrary weighted thresholds. The practical deliverable is a small candidate formulation and an exact reference optimizer. Published maximal-strip-recovery hardness and parameterized algorithms are background, not new claims. |
| 2 | `macse.1` | Develop an exact memory classification and profile recurrence for an explicitly defined ghost-transparent scoring model. This addresses the gap-history obstacle described by the authors; equivalence to full biological FS+ semantics remains open. |
| Parked | `paten2011.1` | The faithful MSLC model was identified, but no valid hardness reduction or useful exact algorithm was obtained. The obstacle is recorded below. |
| Excluded from new work | `sankoff1985.1`–`.3` | Later RNA structural-alignment methods already relax substantial parts of the original restrictions. No claim is made that all three catalogue rows are completely settled; reproducing an existing relaxation would not be a new contribution. |
| Lower priority | `tabei2008.1`, `katoh2008-ncrna.2`–`.3`, `eddy2011.3` | Screened as reserves. Sparsification, cached folding probabilities, and alignment envelopes have extensive existing algorithmic literature. No new result was established in this pass. |

## Earlier-work exclusions

The current main tree and the 100 most recently updated PR records were checked
before selection. No directory or PR matching the selected Darling, MACSE, or
Paten questions was found. Previously attempted sequence-alignment questions
were excluded, including the work in PRs
[17](https://github.com/vltanh/phylogenetics-open-questions/pull/17),
[28](https://github.com/vltanh/phylogenetics-open-questions/pull/28),
[31](https://github.com/vltanh/phylogenetics-open-questions/pull/31),
[53](https://github.com/vltanh/phylogenetics-open-questions/pull/53),
[72](https://github.com/vltanh/phylogenetics-open-questions/pull/72), and
[75](https://github.com/vltanh/phylogenetics-open-questions/pull/75).
The last three cover Allison–Wallace posterior masks, Gramm normalized SP
alignment, and Corpet iteration cycles. This is a bounded duplication check,
not an exhaustive historical novelty certificate.

## Parked MSLC attempt: `paten2011.1`

Primary source: Paten et al., *Cactus: Algorithms for genome multiple sequence
alignment*, Genome Research 21 (2011), 1512–1528,
<https://doi.org/10.1101/gr.123356.111>;
[full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC3166836/).

The candidate is a refinement of the alignment equivalence relation on oriented
sequence positions. Its genome cactus is **recomputed** after that refinement.
The objective maximizes retained alignment weight subject to a lower bound on
the number of block edges in every resulting chain. A refinement may split an
input column into several smaller non-singleton columns.

The construction first contracts adjacency/backdoor-adjacency components,
then three-edge-connected vertex components, and then identifies leaves and
branching vertices of each bridge tree. Removing an alignment relation can
reorganize these components and combine chains. This is not deletion of an
edge from one fixed input cactus.

Consequently, the following proposed shortcuts were rejected:

- A dynamic program over the input cactus alone does not account for candidate
  graph reconstruction.
- A fixed-graph large-girth reduction needs a separate genome-thread realization
  theorem; none was proved.
- Restricting a column to stay whole or disappear omits legitimate refinements
  when the column has several positions.
- Even with two-position columns, removing a homology changes the sequence
  adjacencies, so ordinary edge-deletion gadgets do not transfer automatically.

The remaining concrete route is to construct a literal genome-thread gadget
using only two-position columns and classify its reconstructed cactus after
every permitted refinement. That missing gadget theorem blocked the hardness
attempt. Exhaustive enumeration of all refinements gives decidability but was
not considered a useful new result. No complexity theorem or Palomar theorem
package is claimed for MSLC.

Primary-source searches for `MSLC complexity cactus alignment`, `maximum
weight cactus NP alignment`, and `Cactus alignment filter optimal complexity`
found the original paper and later algorithmic work, but no complexity
classification. The search was not exhaustive. Relevant later source:
[Progressive Cactus (2020)](https://doi.org/10.1038/s41586-020-2871-y).

## Verification policy for this batch

The mathematical arguments, model assumptions, and Lean statement correspondence
were reviewed at source level. Lean compilation, kernel checking, executed
axiom audits, Comparator, and NanoDa were deliberately not run. Executable
checks supplement the proofs and do not establish the unrestricted theorems.
Each completed question has its own directory and PR; no catalogue row is
silently marked solved.
