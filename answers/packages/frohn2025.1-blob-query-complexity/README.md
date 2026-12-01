# Quadratic quarnet-split reconstruction of trees of blobs

**Question:** `frohn2025.1` in the [question catalogue](https://github.com/vltanh/phylogenetics-open-questions/blob/f1b72f26a0a0763302ac7caf90e0f060fc6fd719/questions.tsv), also addressing the quadratic upper bound in `huber2025.2`.

The [paper](docs/paper.pdf) gives an adaptive algorithm reconstructing the tree of blobs of an arbitrary-level binary semi-directed phylogenetic network with **O(n²) quarnet-split queries and O(n²) time**, assuming constant-time access to exact oracle answers. An explicit, deliberately loose bound is **14n² queries**. Frohn et al. gave O(n³) and an Ω(n²) lower bound, so the proposed query order is optimal in their oracle model.

This is an AI-generated research draft requiring mathematical review. The statement uses the network conventions of [Frohn et al. (2025)](https://doi.org/10.1016/j.jcss.2025.103655), including suppression of one- and two-blobs. The counted Lean protocol now includes search, weak-stem expansion and the full sequence of insertions: its bound concerns the **actual list of oracle requests**, with no assumed per-stage query count.

For **generic binary networks under the standard Network Multispecies Coalescent (NMSC)**, the strict-cut concordance-factor decoder supplies this oracle, including anomalous cuts. A deterministic replay theorem gives a finite-data guarantee using the same independent gene-tree sample for all adaptive requests. A verified request cap guarantees **at most 14n² queries on every dataset**. The complete Lean development and all **23 independent Challenge/Solution statements** passed [sandboxed CI on proof commit `c391969d`](https://github.com/vltanh/phylogenetics-open-questions/actions/runs/46283163272/job/141409699685).

## What changes the complexity

1. At a centroid of arbitrary degree, query three incident branches at a time. A branch containing the entire insertion stem, or a strong stem edge, survives. At most two directions remain for exact classification.
2. After choosing an away direction, replace the discarded component by one representative taxon. Its cut persists after insertion, making substitution exact. With `t` active leaves, the next search state has `t' ≤ t/2 + 1`; a continuing state has `t ≥ 4`, hence `t' ≤ 3t/4`.
3. One round costs at most `3t` queries. The geometric potential gives at most `12k` calls to locate an insertion on `k` previous taxa.
4. Expand a weak stem using one-sided cut tests. If it has `s` edges, this costs at most `k(s+1)` calls. Every weak edge is then contracted. Internal-edge conservation bounds the total number contracted across all insertions by the number of insertions, yielding the quadratic total.

The level, number of reticulations, blob degree and taxon count are unrestricted in the exact-oracle result.

## Concordance factors and finite data

[TINNiK, Definition 6 and Theorem 1](https://doi.org/10.1186/s13015-024-00266-2) identifies the local split from the unequal CF coordinate when the other two coordinates agree, for generic parameters on a binary NMSC network. The unequal coordinate can be the **largest or smallest**; the decoder does not assume that the most frequent gene quartet is the split. Frohn et al.'s restriction and normalization conventions transfer this to the split/no-split quarnet oracle.

This identifies the tree of blobs of an **induced four-taxon network**, which can differ from the full tree of blobs restricted to those four taxa. The insertion algorithm handles that distinction.

Fix the deterministic exact-oracle execution trace, with `Q ≤ 14n²` requests, and let `γ > 0` bound below every nonzero CF-coordinate gap on that trace. Estimate CFs from `M ≥ 1` independent true gene trees. Declare a pair of empirical coordinates equal when their absolute difference is at most `γ/2`, and cap the program at `14n²` requests.

- If every coordinate error on the exact trace is strictly below `γ/4`, the decoder recovers every exact answer.
- Agreement only on that fixed trace forces the empirical program to follow the same trace and return the same result. Errors at queries reached only after an earlier error need no extra term.
- Hoeffding's inequality and a union bound give, for `0 < ε ≤ γ/4`,

  ```text
  Pr(wrong tree or budget failure) ≤ 6Q exp(-2Mε²) ≤ 84n² exp(-2Mε²).
  ```

  At `ε = γ/4`, this is `84n² exp(-Mγ²/8)`. Therefore

  ```text
  M ≥ (8/γ²) log(84n²/η)
  ```

  suffices for failure probability at most `η`, for `0 < η < 1`.

The **same gene trees may be reused for every query**. The proof needs independence across sampled gene trees, not across quartet errors. If the margin is unknown, the threshold `τ_M = M^(-1/4)` gives pointwise consistency: eventually `2τ_M ≤ γ`, and failure is at most `6Q exp(-√M/8)`. This limiting deduction is stated in the paper; its asymptotics are not a separate Lean theorem.

The geometric `14n²` bound applies to the exact trace. The verified `limitProgram` cap extends it to every empirical execution: before a request beyond the budget it returns `none`, while any execution fitting the budget retains its full trace and returns `some` of the original value. Thus both an incorrect tree and budget exhaustion count as failure in the probability bound. The result does not assume or establish CF identifiability for Dirichlet inheritance, arbitrary gene-tree estimation error, or a sequence-length guarantee.

### Complete B-quartet output

With exact network-compatible CFs, first reconstruct the tree of blobs, give its edges unit lengths, and compute all leaf distances. A four-taxon set is a B-quartet exactly when its three four-point distance sums are equal. Thus the complete B-indicator table can be output in **O(n⁴) time**, linear in the number of entries, with constant-time CF access. This is progress toward `allman2023.5`: it replaces reconstruction and full-table generation under a network-compatible promise. It does **not** compute the least B-rule closure of an arbitrary noisy classification table in O(n⁴).

## Precisely what Lean verifies

The proof library verifies the **certified query interface**, not a raw graph definition of a semi-directed network. Its inputs explicitly include the geometric consequences of the insertion-stem theorem, exact side classification and validity-preserving updates. The complete network theorem is a paper deduction using Frohn et al.'s Theorem 2, Lemma 3 and the persistent-cut substitution argument. The raw graph model, network-to-interface instantiation, centroid construction and identification of an expansion plan with the graph's weak stem remain **unformalized**. The recursive traversal of an explicit expansion plan and its query count are formalized.

`OracleProgram` has a `done` constructor and an `ask` constructor carrying one request and four answer continuations. Its evaluator returns a value and the ordered trace of requests actually made. The IO interpreter calls its supplied oracle once per `ask`. Side tests stop at their first failure, and a retained branch is classified once with the result cached. The pure trace theorem does not assert a cost semantics for Lean's evaluator.

`counted_linear_search` proves that this program returns the certified answer with trace length at most `12t`, using structural bounds on branch and request-list lengths. `programExpansion_budget` bounds the actual expansion trace by `n(s+1)`, where `s` is the length of the returned weak-edge list. The composed `concrete_reconstruction_budget` derives the full `14n²` trace bound from these programs and the update inequality `edges_after + removed ≤ edges_before + 1`; no per-stage query budget is assumed. Its stronger potential is

```text
total requests + n × final internal edges
    ≤ 14n × number of insertions + n × initial internal edges.
```

| Paper result | Lean declaration |
| --- | --- |
| Tournament certificate | `BlobQueries.tournament_certificate` |
| Tournament value and exact request count | `BlobQueries.programTournament_execution` |
| Persistent-cut forcing gives tournament responsiveness | `BlobQueries.responsive_of_cut` |
| Exact compressed universal cut test | `BlobQueries.compressed_test_iff` |
| Three-quarter contraction | `BlobQueries.compressed_size_contraction` |
| Correct local search step | `BlobQueries.compressed_localStep_sound` |
| Correct terminating search with actual trace ≤12t | `BlobQueries.counted_linear_search` |
| Weak-plan traversal with actual trace ≤n(s+1) | `BlobQueries.programExpansion_budget` |
| Internal-edge conservation | `BlobQueries.ledger_conservation` |
| Full composed reconstruction with actual trace ≤14n² | `BlobQueries.concrete_reconstruction_budget` |
| Agreement on the reference trace implies full-run equality | `BlobQueries.evalOracle_replay` |
| Every capped execution stays within budget | `BlobQueries.limitProgram_queries` |
| A sufficient cap preserves value and full trace | `BlobQueries.limitProgram_exact` |
| Reference-trace agreement gives successful capped recovery | `BlobQueries.limitProgram_replay` |
| Stable CF decoding below one-quarter margin | `BlobQueries.thresholdCF_quarter_margin` |
| CF stability and adaptive trace replay | `BlobQueries.cf_program_replay` |
| Weighted union bound without independent query errors | `BlobQueries.oracle_failure_mass_le_product` |
| Three-coordinate Hoeffding bound | `BlobQueries.cf_uniform_concentration` |
| Composed reconstruction failure bound | `BlobQueries.cf_reconstruction_failure_bound` |
| Capped reconstruction: universal budget and statistical recovery | `BlobQueries.cf_capped_reconstruction_bound` |

The statistical theorem compares with the exact program output and takes its query bound as a hypothesis. `concrete_reconstruction_budget` supplies that bound under the geometric interface contracts. Interpreting the exact output as the tree of blobs also uses the network-interface and generic-CF correspondences. The general capped `6Q exp(-2Mε²)` bound follows by applying the general probability theorem to `limitProgram` and using `limitProgram_exact`; the single capped theorem gives the `84n² exp(-Mγ²/8)` specialization.

Lean is pinned to `v4.37.0-rc1`. The protocol, compression and replay modules use Lean's standard library. Real-valued CF stability and probability bounds use the project's pinned Mathlib dependency. Intentional `sorry` placeholders belong only in the independent Challenge. The biological identifiability theorem, graph instantiation, complete B-table output and unknown-margin limit are explicitly paper-level deductions, not hidden axioms in the Lean library.

### Verification status

[CI run 46283163272, job 141409699685](https://github.com/vltanh/phylogenetics-open-questions/actions/runs/46283163272/job/141409699685) passed for proof commit `c391969d42e4046359129734293a582b5cea9b12`. It built the complete library and submission modules, audited **774 project declarations** with only `propext`, `Classical.choice`, and `Quot.sound`, and verified all **23 Challenge/Solution statements** and their definitions with the default **sandboxed Comparator**. Both Lean's kernel and the independent **NanoDa** checker accepted the exported solution. Exact package synchronization and the 206 exact-oracle families and 27 targeted stress cases also passed.

The same CI run built and executed [`lean/scripts/CountedSmoke.lean`](lean/scripts/CountedSmoke.lean) as native code. Across two complete insertions, all 20 effectful oracle calls matched the pure program trace and final state, exercising cached classification, short-circuiting and weak-edge traversal. A cap of 5 stopped before the sixth call, and a cap of 20 preserved the complete result and trace. Reproduce with `lake exe counted-smoke`.

**Historical local diagnostic.** [`checks/comparator-local.json`](checks/comparator-local.json) records the earlier eight-statement package's acceptance by Lean's kernel and NanoDa. Its `sandboxed: false` records use of Comparator's documented `--inadvisably-no-sandbox` mode because the workspace could not create Bubblewrap's network namespace. This historical file does not certify the current package; the current 23-statement sandboxed verification is the CI run linked above.

## Reference implementation

[`checks/reconstruct.py`](checks/reconstruct.py) implements the compressed centroid algorithm using only a callable quarnet-split oracle. Leaves have distinct nonnegative integer labels; internal nodes have negative labels. An oracle returns either `None` or an unordered split represented by `frozenset((frozenset(pair1), frozenset(pair2)))`.

```python
from reconstruct import Reconstructor

solver = Reconstructor(oracle)
tree = solver.reconstruct(range(n))
print(solver.calls, solver.contractions)
```

[`checks/verify.py`](checks/verify.py) compares the output with independently computed common splits on 206 exact tree-family oracles. This includes all single trees and pairs through five taxa and selected larger families. The largest observed query count is 21. These are implementation checks, not evidence replacing the unrestricted proof or a biological-data benchmark.

[`checks/stress.py`](checks/stress.py) adds **27 targeted deterministic cases at 16, 32 and 64 taxa**, constructing balanced trees, caterpillars and two-tree relocation families directly, with three insertion orders each. Its oracle independently resolves quartets from graph distances; expected output is the intersection of the original trees' edge splits. The cases exercise **six search rounds in one insertion, 59 weak edges contracted in one insertion, and a vertex of degree 63**. Their largest query count is 2,792. The checks assert these coverage conditions as well as exact reconstruction and the query bound.

The implementation's work accounting was checked alongside these cases. A search round traverses or copies only O(t) active vertices and incidences, and classifies at most two branches. During weak-stem expansion, the unvisited branch components at each vertex are disjoint, and an outside-anchor scan examines at most `|A|+1` taxa. Contraction updates each boundary incidence once. Thus the Python implementation has O(n²) ordinary work when integer-key dictionary and set operations have their usual expected constant cost; the independent oracle preparation and expected-output computations belong to the test harness.

## Reproduce

```sh
cd lean
lake build
lake exe counted-smoke
lake env lean scripts/Audit.lean
python3 scripts/check_package.py
lake comparator --config=palomar/BlobQueries/comparator.json
cd ..
python3 checks/verify.py
python3 checks/stress.py
cd docs
tectonic paper.tex
```

Comparator needs `nanoda_bin` on `PATH` and a working Bubblewrap installation for its default sandboxed mode. `latexmk -pdf paper.tex` is an alternative on a complete TeX installation. The Palomar directory contains an independent Challenge, a Solution restating its statements, Comparator configuration, and metadata. Submit this directory's `lean/` project path, with the **interface-only formalization scope** in the metadata preserved. Preparing these files does not constitute a Palomar submission or external review.

## Remaining work

The mathematical draft claims the unrestricted quadratic oracle result and the stated generic-NMSC statistical application. Independent review should especially examine preservation under boundary compression and the CF-to-quarnet normalization bridge. Full formalization still needs a semi-directed network model, the published stem/side-test theorems, the pendant-cut substitution bridge, centroid existence and construction of valid graph-level expansion plans and updates. The statistical guarantee does not replace these geometric obligations. A production empirical-CF pipeline, missing-taxon treatment, gene-tree estimation-error analysis and finite-data benchmarks remain additional work. The Python API currently accepts an exact quarnet oracle; the request cap is implemented in the Lean query program.

## Credits and license

The-Anh Vu-Le directed the project. OpenAI Codex agents developed the argument, Lean proof, code, and draft. Separate agents reviewed the counted protocol, statistical hypotheses, source-to-paper correspondence, and rendered manuscript. No independent human review is claimed. [Apache-2.0](LICENSE), following the source repository's license.
