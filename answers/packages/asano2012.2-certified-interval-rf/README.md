# Certified Robinson–Foulds comparison across different leaf orders

**Question:** [`asano2012.2`](https://github.com/vltanh/phylogenetics-open-questions/blob/f1b72f26a0a0763302ac7caf90e0f060fc6fd719/questions.tsv), posed by Asano et al. (2012): can the Robinson–Foulds distance between two level-`k` networks be computed faster using their compact interval representations when both networks have level greater than one?

This directory gives an exact comparison method for **cluster multisets represented by intervals in different leaf orders**. Shared random leaf weights propose matching clusters. Exact rectangle counts verify every proposed match. A collision causes a retry; an accepted answer is always correct. The method applies to arbitrary numbers of taxa, vertices and intervals.

- [Paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Lean algorithm and end-to-end soundness theorem](lean/IntervalRF/Algorithm.lean).
- [Runnable Python implementation](checks/interval_rf.py).
- [Palomar Challenge](lean/palomar/IntervalRF/Challenge.lean), [Solution](lean/palomar/IntervalRF/Solution.lean), [configuration](lean/palomar/IntervalRF/comparator.json) and [metadata](lean/palomar/IntervalRF/formalization.yaml).

## Result and scope

Let `M` be the total number of cluster occurrences and `s` the largest number of intervals in a cluster. The two networks may use unrelated compact leaf orders.

| Result | Guarantee |
|---|---|
| Exact equality test | A pair of clusters is equal precisely when its intersection has the size of each cluster; the intersection is a sum of rectangle counts. |
| Prefix fingerprints | Two prefix lookups per interval compute a shared, order-independent fingerprint. |
| Executable certified trial | The Lean checker evaluates exact certificates. Every returned integer is **twice the true multiset RF distance**, with duplicate clusters retained. |
| Collision and retry bound | Any finite additive group of size `q ≥ 2M²` suffices; no prime modulus is required. Each independent uniform trial succeeds with probability at least `1/2`, and rejection through `t` trials has probability at most `2⁻ᵗ`. |
| Verified rectangle-query bound | At most `M s²` queries per trial, without fixing `M`, `s` or the number of taxa. |
| Proposed fast refinement; not verified | The target expected time is `O(n + Ms + M log(M+1) + (n + Ms²) log(n+1))` for compressed input, conditional on the sorting/range-counting refinement and its standard cost analysis. |

The first five rows are covered by the Lean proofs; the probability wording is the direct interpretation of proved finite counting inequalities. The expected time row also uses ordinary sorting, the standard Fenwick data structure and the geometric-series calculation. Those implementations and the published graph-to-interval construction are **outside the machine-checked scope**.

Asano et al.'s interval construction gives `s ≤ k+1` in `O((k+1)e)` time. Combining it with the proposed fast refinement targets an expected near-linear algorithm for fixed `k`. Proving that refinement and its graph-level runtime is **remaining formalization work**, not a completed Lean theorem. The package advances the original algorithmic question with a verified exact core and an unverified fast implementation. Novelty beyond the cited earlier hashing methods still merits independent specialist review.

## Why different leaf orders cease to be a problem

Number the leaves under the two orders by `p` and `q`. Place one point `(p(x), q(x))` for every leaf `x`. A cluster from the first network and one from the second intersect in a disjoint union of rectangles, one rectangle for each pair of intervals. Exact rectangle counts recover the intersection size without listing its leaves.

A common random weight for each leaf produces a fingerprint that is independent of the leaf order. Prefix sums in each order compute fingerprints from interval endpoints. Sort these fingerprints, choose one representative per bucket, and certify every bucket member against its representative. All accepted buckets contain one actual cluster. Counting occurrences per side then preserves the **multiset** symmetric difference, including half-integer RF distances.

## Formal statements

All declarations below are in namespace `IntervalRF`.

| Paper | Lean declarations |
|---|---|
| Theorem 1 | `overlap_eq_inter_card`, `equality_certificate_iff`, `rectangle_query_count`, `rectangle_query_bound` |
| Theorem 2 | `intervalFingerprint_eq`, `prefix_fingerprint_eq` |
| Theorem 3 | `checker_accepts_iff`, `certifiedTrial_sound`; multiset bridge `card_sub_map`, `rfTwice_map_of_injOn` |
| Theorem 4 | `collision_seed_bound`, `bad_seed_bound`, `at_most_half_bad`, `retry_tail_bound`; actual-checker bridge `rejectedSeeds_eq_badSeeds`, `certified_retry_tail` |
| Theorem 5 | `trialQueries_bound` |

The main soundness theorem does not take fingerprint injectivity or decoded representative equality as a premise:

```lean
theorem certifiedTrial_sound (A B : List (EncodedCluster α)) (w : α → G) (d : ℕ)
    (h : certifiedTrial A B w = some d) :
    d = rfTwice ((A : Multiset (EncodedCluster α)).map EncodedCluster.decode)
      ((B : Multiset (EncodedCluster α)).map EncodedCluster.decode)
```

`EncodedCluster` stores a position function, intervals and their pairwise disjointness invariant. `certifiedTrial` computes bucket representatives, evaluates the exact rectangle certificates and either rejects or returns the key-multiset distance. Its specification uses repeated `List.find?` calls; the Python implementation obtains representatives by one sorting pass. The formal query bound counts rectangle calls, not the time taken by this specification's representative lookup.

## Running the implementation

The Python implementation uses only the standard library:

```python
from checks.interval_rf import EncodedNetwork, certified_rf

left = EncodedNetwork.from_clusters(
    ("a", "b", "c", "d"),
    [{"a", "c"}, {"a", "c"}, {"a", "b", "d"}, {"d"}],
)
right = EncodedNetwork.from_clusters(
    ("c", "a", "d", "b"),
    [{"a", "c"}, {"a", "b", "d"}, {"d"}, {"d"}],
)
twice_distance, statistics = certified_rf(left, right, seed=1)
assert twice_distance == 2  # RF distance is 1.
```

For compressed input, instantiate `EncodedNetwork(order, clusters)` with each cluster a sorted tuple of disjoint, nonadjacent inclusive intervals. `from_clusters` is a convenience conversion from explicit sets and is excluded from the compressed-input complexity claim. Every vertex contributes one row, even when several vertices induce the same cluster.

A pseudorandom generator is used in the reference code. Correctness is independent of randomness; the stated retry bound assumes independent uniform sampling. `max_trials` optionally limits retries and raises an exception when exhausted instead of returning an uncertified answer.

## Reproduction

Lean and Mathlib are pinned to `v4.37.0-rc1` with a committed dependency manifest.
The [verification snapshot](checks/verification-status.md) records the successful
remote build of all seven proof modules and both Palomar wrappers, the strict
axiom audit, synchronization and Python checks. Comparator replay passed in
Lean, NanoDa and con-ron for all eleven advertised statements.

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python3 scripts/sync_challenge_defs.py --check
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh
cd ..
python3 checks/verify.py
cd docs
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

The Challenge imports only canonical Mathlib/Lean modules. Its definitions are copied verbatim from the library, and its theorem statements match the Solution. The synchronization check also ensures that the project-level metadata and Comparator configuration exactly match their canonical copies under `palomar/IntervalRF/`. The proof development contains no placeholders; the Challenge contains deliberate statement-only `sorry` stubs.

The independent Python checks cover 29,635 exact rectangle counts, 414 accepted and 564 rejected deliberately collision-heavy seeds, and 140 random multiset comparisons against an uncompressed oracle. They include duplicate clusters, empty clusters, empty leaf sets, a false equal-size fingerprint match and an odd twice-distance. These are correctness checks, not performance benchmarks.

## Remaining work

The verified core is complete. To obtain a fully verified fast graph-level implementation, formalize the sorting/bucket refinement, the offline range-counting program and its machine-cost bound, and the published level-`k` interval construction. A separate literature and human mathematical review is needed before claiming a settled new research result or registry acceptance. The package prepares a submission; no registry submission has been made.

## Prior work

- Asano, Jansson, Sadakane, Uehara and Valiente (2012), [Faster computation of the Robinson–Foulds distance between phylogenetic networks](https://doi.org/10.1016/j.ins.2012.01.038). Source problem, multiset convention and interval preprocessing.
- Sul and Williams (2007), [A randomized algorithm for comparing sets of phylogenetic trees](https://doi.org/10.1142/9781860947995_0015). Earlier randomized fingerprints for tree RF comparison.
- Carter and Wegman (1979), [Universal classes of hash functions](https://doi.org/10.1016/0022-0000(79)90044-8). Universal-hashing background.
- Fenwick (1994), [A new data structure for cumulative frequency tables](https://doi.org/10.1002/spe.4380240306). Standard data structure for the external runtime consequence.

## Credits and license

The-Anh Vu-Le directed the work. OpenAI Codex developed the proofs, Lean code, Python implementation and manuscript. No independent human mathematical review is claimed. The source is Apache-2.0; cited articles retain their own copyrights. The Palomar metadata records the automation and formalization scope.
