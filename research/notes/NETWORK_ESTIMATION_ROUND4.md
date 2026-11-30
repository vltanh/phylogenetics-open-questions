# Network estimation: fourth research round

## Selection

This round starts from main commit `0960bcc7ac47dc7e28b8be676aaefecac5665507`.
It continues the work in PR #30 with three different catalogue questions.
The repository uses root-level question directories; the older `random-notes/`
prefix is absent. Existing packages and open PRs #6–41 were screened for overlap.
Three agents investigated separate problems, followed by cross-review.

| Priority | Question | Reason | Package |
| --- | --- | --- | --- |
| 1 | `li2014.3` | A precise minimum-cluster bottleneck with a route to a complete polynomial algorithm and a stronger global optimality result. | [Soft-cluster reduction](../../drafts/li2014.3-minimal-shared-clusters/variants/li2014.3-soft-cluster-reduction/) |
| 2 | `byrka2010.1` | The oldest selected question; exact finite-size optimization would supply attaining networks and sharpen the source's universal triplet-coverage guarantee. | [Full-triplet dynamic program](../../drafts/byrka2010.1-full-triplet-dp/) |
| 3 | `gambette2012-quartets.1` | A concrete preprocessing question with an explicit implementation and independently checkable graph certificates. | [Quartet oracle](../../drafts/gambette2012-quartets.1-quartet-oracle/) |

These priorities reflect the outcome of the initial investigations. Age favored
the triplet question, while the cluster route ultimately offered the strongest
complete result. All three routes were developed concurrently.

## Results

### Minimum soft clusters and longest reduction sequences

The source's cluster is a union of sibling subtrees, allowing refinements of
multifurcations. It is not restricted to clusters already represented by nodes.
For a finite family of input clusters, start from a pair of taxa and repeatedly
add any input cluster that crosses the current set. Every addition is forced
in any compatible superset. The process gives the unique least compatible
superset, independently of scheduling. Every inclusion-minimal nontrivial
common soft cluster is one of these pair closures, so enumeration over pairs
finds every minimal cluster and a minimum-cardinality one.

The exchange argument strengthens this local algorithm. A minimal compatible
cluster of size at least three is compatible with every other stable cluster.
A stable pair consists of input twins; moving one leaf beside the other
transforms any admissible hierarchy into one containing the pair without
decreasing its size. Consequently every minimal choice can occur in a maximum
hierarchy. Literal contraction of that cluster removes exactly its size from
the hierarchy cardinality and one less from the taxon count. Induction proves
that **every complete sequence of minimal-cluster contractions has maximum
length**, including every choice between tied minimal clusters.

The result holds for any finite number of complete rooted input trees, with
arbitrary degrees and the same leaf set, and more generally for an arbitrary
finite input cluster family. The convention counts the final contraction of
all remaining taxa. Omitting this final step subtracts one when there are at
least two initial taxa and does not change the optimizing choices. It does not
claim a solution for arbitrary missing-taxon profiles, weighted reduction
objectives, or the hybridization-number optimization itself.

The worklist closure uses `O(mn)` indexed taxon/cluster operations, where `m`
is the number of input clusters. Pair enumeration uses `O(mn³)` operations,
and repeated contraction gives an elementary `O(mn⁴)` bound; for two rooted
trees this is `O(n⁵)`. The formal proof covers the sibling-union bridge,
least closure, pair characterization, exchange, literal quotient transport,
termination and global optimality. Machine-level Python costs are a separate
implementation boundary. The adjoint and saturated-patchwork background is
credited to Dress, Moulton, Steel and Wu.

### Exact finite-size full-triplet optimization

Subtracting one displayed triplet per three-taxon set gives an excess count.
An edge side of a generator interacts with the remaining sides only through
its total mass and an integer coefficient. If the attachment sizes are
`a₁,…,a_q`, its contribution is

\[
\sum_h E(a_h)+B\sum_{h<j}a_h a_j.
\]

Thus a side can be optimized without enumerating its exponentially many
compositions:

\[
H(s,B)=\max_{1\leq a\leq s}
       \bigl(E(a)+H(s-a,B)+Ba(s-a)\bigr).
\]

Combining this recurrence with the finite generator catalogue computes all
level-2 finite-size optima through `N` in `O(N⁸)` arithmetic operations and
`O(N²)` words of tables, with attaining literal networks. The same argument
gives `O_k(N^(5k−2)+N³)` operations at every fixed level `k≥1`.
Root recipes only read smaller sizes; terminal-side occupancy and parallel-arc
constraints are enforced. The original relabelling theorem turns an attaining
full-set topology into the best universal coverage guarantee at that taxon
count.

The Lean draft proves the allocation identities, exact side optimization,
attained finite recursive optimum, state bounds and literal probe
certificates. The published graph-to-generator decomposition and the general
graph interpretation of allocation categories are reviewed prose, not Lean
graph-theory theorems or assumed project axioms. The limiting coverage constant
and a closed description of all maximizing shapes remain open; the catalogue
therefore records a partial result.

### An explicit quartet oracle

An undirected quartet is consistent precisely when its two paired paths can be
chosen vertex-disjoint. Bridge preprocessing reduces each query either to a
forced split or to four ports of one blob. Suppressing unmarked degree-two
vertices leaves at most `2k+2` kernel vertices. Generator-side identities and
relative port orders permit all possible local answers to be tabulated before
queries begin.

For `N` input vertices and `n` leaves, preprocessing takes
`O(N+n²+f(k)n)`, each query takes `O(1)`, and enumeration takes
`O(N+n²+f(k)n+n⁴)`, with `f(k)=O((1+k)⁵4^k)`.
The separate input term is necessary because two-port blob chains can make
`N` arbitrarily large at a fixed leaf count. The program implements the whole
preprocessing and query pipeline, plus optional literal reduction certificates.

General bounded-treewidth MSO enumeration already implies fixed-level
asymptotics. The contribution pursued here is an elementary explicit oracle
and graph-certificate specialization; no first-existence claim is made.
The Lean targets prove bridge rules, four-component reduction, suppression,
trace transport, exact subset enumeration and count identities. Extraction of
the bridge tree, dispatch to its central blob, and runtime analysis are
identified implementation/prose boundaries. The question remains partial
because no fourth-power bound uniform in growing `k` is obtained.

## Routes parked

* **Kannan–Wheeler 2014.1/.2, reticulation augmentation.** In the source's
  binary temporal tree-child class, completing to `n−2` reticulations and the
  capacity `n−2−r` follow from the standard ranked event-conversion operation
  described by Caraceni, Fuchs and Yu, *Bijections for Ranked Tree-Child
  Networks*, sections 3–4
  ([author paper](https://web.math.nccu.edu.tw/mfuchs/bijection-RTCN-final.pdf)).
  At a nonroot branching event, subdivide one child edge and a concurrent
  outside tree lineage, then connect the new donor to the new reticulation.
  Deleting the new arc recovers the old network after suppression. Event
  counting gives `b+r=n−1`; converting the `b−1` nonroot branching events
  gives every intermediate count through `n−2`. This is recorded as a short
  consequence of existing machinery, without a new-result package, Lean
  verification, or a catalogue claim of novelty. The cited paper does not
  explicitly state this arbitrary-network capacity question.
* **Willson 2013.3, higher-indegree distance formulas.** Existing PRs #16 and
  #20 already cover nearby all-indegree and inheritance-identifiability
  results. The remaining unknown-topology reconstruction problem needs a
  distinct argument; work moved to quartet preprocessing.
* **Althaus 2008.3, arbitrary mutation costs.** The primary model in Naujoks's
  dissertation includes mutation costs plus a penalty for switching parental
  sequence origin ([dissertation](https://d-nb.info/1051324181/34), section 1.9).
  A fixed-graph Sankoff/Viterbi extension does not by itself justify the
  original global reconstruction and pruning rules. This route was parked
  before claiming a general algorithm.
* **Optimizing one published level-2 proportion vector.** A small numerical
  improvement would not establish the optimal topology. Work instead pursued
  the exact all-size dynamic program above.

## Verification and submission status

Each question directory follows the reference layout: README, TeX and PDF
paper, Lean project with pinned toolchain and Mathlib, independent
Challenge/Solution statements, comparator configuration, v0.4 metadata,
source-audit commands and independent executable checks.

| Package | Independent checks | Lean targets |
| --- | --- | ---: |
| Full-triplet optimization | Four independently enumerated level-2 generators; 5,757 probe-position comparisons; 20 attaining graphs scored directly; 1,282 uncompressed constructions through five taxa; 20 comparisons with the published level-1 recurrence. | 22 |
| Quartet oracle | 86 networks; 10,101 taxon-set decisions; 6,192 query-order decisions; 474 valid certificates and 474 rejected answer corruptions; all 3,264 quartet decisions on simple graphs with four or five vertices; 1,152 suppression checks. | 15 |
| Soft-cluster reduction | 1,324 arbitrary cluster families; 19,984 seed closures; 268 rooted tree hierarchies; 693 two-tree profiles; 1,927 exhaustive maximum-hierarchy comparisons covering every recursive minimal-choice tie; 1,057 literal quotient/lift cases. | 29 |

No Lean compilation, runtime axiom audit, NanoDa execution or Comparator
acceptance is claimed. All proof-bearing Lean files contain complete proof
drafts; holes are confined to the intentional Challenge targets. Independent
finite tests support the algorithms but do not replace the general proofs.
The 66 target statements match their independent Challenge/Solution headers;
the three metadata files pass the official v0.4 schema. All three PDF manuscripts
were rendered and visually reviewed. The Palomar packages are prepared for
submission; no external submission has been made. Publication priority and full
proof elaboration remain review tasks.

## Primary problem sources

* Byrka, Gawrychowski, Huber and Kelk (2010), *Worst-case optimal approximation
  algorithms for maximizing triplet consistency within phylogenetic networks*,
  section 4, p. 71. [DOI](https://doi.org/10.1016/j.jda.2009.01.004).
* Gambette, Berry and Paul (2012), *Quartets and Unrooted Phylogenetic Networks*,
  section 8. [DOI](https://doi.org/10.1142/S0219720012500047).
* Zhijiang Li (2014), *Fixed-Parameter Algorithm for Hybridization Number of
  Two Multifurcating Trees*, section 7.1, p. 83, and chapter 8, p. 96.
  [University record](http://hdl.handle.net/10222/53976).

The manuscripts give fuller source attribution and exact formalization maps.
