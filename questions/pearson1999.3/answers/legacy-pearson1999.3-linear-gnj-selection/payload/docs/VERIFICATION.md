# Original selection rule and executed verification

Reviewed December 1, 2026. This complete theoretical improvement remains Claimed. No complete published version of the same multiple-parent quality/diversity acceleration was verified in the bounded source review.

## Literal source and prior work

Pearson, Robins and Zhang (1999), p.807, retain the cheapest Q partial solutions, split the remainder by topological distance to a best solution, then take floor(D/G) cheapest from each occupied group and assign remaining seats to farthest groups. Ties are arbitrary. Page 815 identifies sorting every candidate as the bottleneck and invites reducing that work. The full published passages were read directly, as was Section 3.5 of the earlier author manuscript. [Published source](https://doi.org/10.1093/oxfordjournals.molbev.a026165), [author manuscript](https://csaws.cs.technion.ac.il/~moran/COURSES/papers/robins98generalized.pdf).

The unit here is a parent/proposed-join record, with a fixed tie priority coupled between reference and accelerated selectors. Multiple histories can produce the same topology. Neither inspected selection description specifies topology deduplication; it is not silently added. A variant suppressing topological duplicates must supply its eligible stream and charge that processing. The source also leaves undersized groups unspecified. The package implements clipped quotas and capacity-aware redistribution; both agree with the published formula when quotas are available.

Deterministic linear selection is classical; the BFPRT author-hosted primary paper was inspected. The algorithm uses that standard tool, not a new median-selection theorem. Day's labelled-tree comparison is credited background. The official RapidNJ description and author paper identify canonical single-tree NJ rather than the multiple-parent quality/diversity rule. Source and focused GNJ-sorting searches found no complete prior version of this same acceleration; this is not a proof of priority. [BFPRT](https://people.csail.mit.edu/rivest/pubs/BFPRT73.pdf), [RapidNJ authors](https://birc.au.dk/Software/RapidNJ/).

## Complete algorithm and cost model

The score callback supplies complete comparable cross-parent candidate costs and is repeatable. A criterion ranking children of one parent need not compare different parents correctly. The method preserves quality winners and cheapest records in each distance tier under the same total tie order. Constantly many evaluator sweeps are charged in the original O(Kn²)-per-stage scoring model. It is not a claim that an arbitrary expensive callback runs in constant time.

Buffered linear selection prunes only records already preceded by enough retained keys; future arrivals cannot revive them. Once the best reference is known, distance tiers are fixed. Quota computation, capacity-aware queues and bounded-digit ordering avoid sorting the full candidate list. Output is in coupled history order; separately sorting winners for presentation is optional.

For a shared parent, each child adds exactly one new nontrivial split. Parent/reference preprocessing and DFS interval indexing determine membership of a candidate union of two active components in constant time. Component sizes and bounds handle complements when the union contains the orientation leaf. Labelled components are disjoint and nonempty. Initial n² scratch allocation, tree traversal, tuple/key and scoring work are charged, giving total O(Kn³) in the source scoring model. Finite word arithmetic and exact total-order comparisons are assumed; bit complexity and universal wall-clock speedup are not claimed.

All seven original public/private library headers and every original mathematical source, definition, Challenge/Solution/config and pin are byte-identical. The six targets verify cutoff pruning, merge stability, stratified pruning, nominal quota arithmetic, the one-split identity and interval membership. Their natural-number keys explicitly represent a finite order embedding; the implementation compares scores/tie keys and does not compute a full sort just to obtain ranks. Concrete tree traversal, the actual split/index bridge, selection/radix implementation and runtime are manuscript proofs rather than hidden Lean algorithm oracles. No claim of a recursively verified GNJ implementation is made.

## Executed checks

The full Lean 4.37.0-rc1 / Mathlib 31ce06eaadf4a200c0e1407c5f10953cf606b8f8 build and all six target audits pass. Comparator accepts under NanoDa and Lean. The enforcing audit checks 24 library/Solution declarations, including private/generated helpers, using only propext, Classical.choice and Quot.sound. Intentional Challenge holes are excluded. Runtime log hashes are in checks/kernel-verification.json.

The independent full-sort reference constructs actual child topologies and split sets. It agrees on 24,794 distance tiers, 3,696 complete selected beams including history order, and 3,840 independent quota vectors. Static checks compare full target signatures, copied definitions, admissions, pins and official v0.4 schema. The rebuilt PDF and deterministic source-parity archive were checked. Raw/canonical copies are provenance copies of one contribution. No external registry submission or human peer review is claimed.
