# Network estimation: third research round

## Scope and selection

This round starts from `0960bcc7ac47dc7e28b8be676aaefecac5665507` of
`vltanh/phylogenetics-open-questions`. In this repository the catalogue and
question directories are at the root; the older `random-notes/` prefix is not
part of their repository paths.

Three agents investigated separate questions. Selection favored older, specific
questions with a short route to a falsifiable statement or a useful exact
characterization. Existing main-branch packages and open PRs #6–25 were checked
to avoid duplicating active work, especially the network-estimation packages in
#20 and #24 and the Willson reconstruction package in #16.

| Priority | Question | Reason for selection | Package |
| --- | --- | --- | --- |
| 1 | `huson2010.6` (2010) | A precise consensus conjecture with a directly checkable algorithmic counterexample. | [Strict supernetworks](huson2010.6-strict-supernetwork-counterexample/) |
| 2 | `snir2009.1` (2009) | Exact state reduction could reduce repeated likelihood calculations; its limitations also matter for optimization. | [NET-HMM aggregation](snir2009.1-uniform-hmm-aggregation/) |
| 3 | `bryant2017.1` (2017) | A precise weighting conjecture with consequences for comparing networks of different complexity. | [Weighted softwired inference](bryant2017.1-weighted-softwired/) |

The NET-HMM question is older, but the consensus counterexample has the clearest
route to a complete answer. The more recent weighting question was chosen over
older broad algorithm-design questions because its intended objective is
explicit and its correction affects network ranking.

## Results and boundaries

### Strict supernetworks

The four quartet inputs are `ad|bc`, `ac|bd`, `ab|ce`, and `ab|de`.
Their complete input split encodings include all pendant edges. Two productive
Z-operations produce `abd|ce` and `abc|de`. Both full splits occur in every input
tree relevant to them, yet their four pairwise intersections are nonempty.

A full 14-step, fixed-array execution provides an explicit terminal certificate.
The terminal strict output consists of the five pendant splits and those two
incompatible splits. This is a claimed refutation of the conjecture under the
literal algorithm and support definition in the source, rather than a change
to the meaning of support. The package also examines persistence under further
Z-operations, enlargement of the taxon blocks, and a sufficient coverage
condition restoring compatibility. No smallest-counterexample claim is made.

### Exact NET-HMM aggregation

The source already limits transitions to single-coordinate changes. The
ordinary sparse update is therefore not a new algorithmic contribution.
The package instead studies exact state aggregation that remains valid while
the allowed transition parameters vary. It separates free directed-edge
parameters, direction-specific coordinate parameters, and symmetric coordinate
parameters. These parameter restrictions are different models and are not
silently imposed on the source's unrestricted optimization problem.

General Markov-chain lumpability and exact HMM filtering are established
background. The contribution pursued here is a switching-cube classification,
an executable reduction certificate, and a literal network obstruction to
merging switchings merely because they display the same tree. The broad request
for faster general NET-HMM optimization remains partial. The obstruction applies
to quotienting an existing full switching-cube process; it does not invalidate an
HMM specified directly on distinct displayed trees. Exact numerical theorems use
rational weights, and certificates must cover the emissions and parameter values
for which a reduction will be reused.

### Weighted softwired inference

For the source's maximum-over-trees objective, a fixed positive tree weight
`w(T)` changes a parsimony score `p(T)` into

\[
p(T)-\frac{\log w(T)}{\log r}.
\]

This is an additive correction. The tree-profile identity of Tuffley and Steel
and the logarithmic transformation are established background. The draft gives
the exact comparison including ties, deals explicitly with zero weights, and
examines the resulting comparison between networks.

If weights are uniform separately within each network, an alignment of length
`k` acquires the additional term `k log_r |D(N)|`. A binary network with one
reticulation and two binary characters gives a strict reversal: softwired
parsimony scores are 2 versus 3, while uniformly weighted likelihoods are 1/64
versus 1/32. The scope concerns the source's maximum criterion; it does not
silently replace it by a mixture likelihood or assume the same substitution
parameters must optimize all displayed trees simultaneously.

## Routes stopped or not claimed

* **Neighbor-Net edge weighting, `neighbor-net.1` (2004).** The 2023 paper
  [*NeighborNet: improved algorithms and implementation*](https://doi.org/10.3389/fbinf.2023.1178600)
  already develops fast matrix operations and several nonnegative least-squares
  methods. Repackaging those algorithms would not answer a new open problem.
  This round makes no new claim on that question and leaves its catalogue row
  unchanged.
* **A sparse NET-HMM update.** Reading the original paper showed that the
  single-coordinate sparsity was already part of its model. Work moved to
  parameter-uniform aggregation and its obstructions.
* **General likelihood aggregation from equal emissions.** Equality of emission
  values is insufficient: transition probabilities into every proposed block
  must also agree. The package retains this condition explicitly.
* **Multiplying ordinary parsimony by a tree-dependent constant.** Unshifted
  zero mutation counts remain tied under every such multiplier, although their
  positively weighted likelihoods can differ. The additive objective is the
  calibrated extension studied here.

## Verification standard for this round

The user requested reviewed **draft** Lean proofs and did not require
compilation. The packages therefore contain complete proof scripts, independent
Challenge/Solution statements, pinned project metadata, and reproducible
checks. Source review, statement correspondence, and independent finite
calculations are separate from proof-kernel verification.

No Lean compilation, runtime axiom audit, NanoDa check, or Comparator acceptance
is claimed for this round. Challenge placeholders are intentional; proved
library and Solution files must contain no proof placeholders or added axioms.
Palomar submission files are prepared, but no external submission has been made.
Each README records its exact theorem map and remaining formal boundary.

| Package | Independent finite checks | Matching Lean targets |
| --- | --- | ---: |
| Strict supernetworks | Four literal input graphs; all 14 productive moves; terminal strict set; 243 block-expanded graph profiles. | 8 |
| NET-HMM aggregation | All 4,158 partitions in dimensions 0–3; 834 emission-minimality cases; 105 exact rational likelihood comparisons; nine explicit path sums. | 20 |
| Weighted softwired inference | 32 all-pattern suppression comparisons; 32 direct endpoint likelihood maxima; 162 weighted-order cases; 200 quotient-bound cases; 20 repeated reversals. | 23 |

The 51 target statements are restated exactly between each Challenge and its
Solution, with shared canonical definitions. All three metadata files pass the
official v0.4 schema. Separate agents cross-reviewed the manuscripts and source.
The HMM review found and corrected a quadratic representative-selection loop;
its stated certification cost now matches the reference implementation, and its
propagation bound is explicitly separated from preprocessing. PDF manuscripts
are included alongside their TeX sources.

## Primary sources

* Huson, Rupp, and Scornavacca (2010), *Phylogenetic Networks: Concepts,
  Algorithms and Applications*, Algorithm 11.2.1 and Definition 11.2.2,
  pp. 269–271. [DOI](https://doi.org/10.1017/CBO9780511974076).
* Snir and Tuller (2009), *The NET-HMM approach: phylogenetic network inference
  by combining maximum likelihood and hidden Markov models*, especially the
  transition model and Section 4. [DOI](https://doi.org/10.1142/S021972000900428X).
* Bryant, Fischer, Linz, and Semple (2017), *On the quirks of maximum parsimony
  and likelihood on phylogenetic networks*, Sections 4–5.
  [DOI](https://doi.org/10.1016/j.jtbi.2017.01.013).

The original source definitions and targeted follow-up searches were checked on
29 November 2026. Search results are not an exhaustive publication-priority
certificate. The manuscripts credit established results and identify their own
new claims separately.
