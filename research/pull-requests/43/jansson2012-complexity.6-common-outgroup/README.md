# Exact common-outgroup MinIS and linear BUILD losses

**Question:** `jansson2012-complexity.6` — complexity and approximability of a compatible supertree with as few additional rooted triplets as possible.

**Status: partial answer with a complete tractable subclass.** General MinIS NP-hardness and an `O*(4^N)` exact algorithm were already proved by Jansson, Rajaby, and Sung (2018). This package gives an exact algorithm for every common-outgroup input and proves that standard BUILD has unbounded approximation loss. General polynomial-time approximability remains unresolved here.

## Results

Let every input triplet be `xy|z`, let the leaves be exactly the union of input labels, and let `m` be the number of ingroup leaves. For the pair graph `G`, every vertex therefore has a neighbor. The tree whose root has `z` and a single unresolved star on all ingroup leaves is optimal:

\[
\operatorname{OPT}_{\rm total}=\binom m2,
\qquad
\operatorname{OPT}_{\rm additional}=\binom m2-|R|.
\]

The lower bound uses an injection into actual oriented displayed triplets, and applies to **every feasible output tree**. It does not assume that an optimal tree has a prescribed shape.

For `N = 2s + 1` leaves, two complete pair-graph components and two star components both make BUILD output two unresolved ingroup clades:

| Quantity | Value |
|---|---:|
| Optimal total triplets | `2s² − s` |
| BUILD total triplets | `s³ − s` |
| Total approximation ratio | `N/4 − 3/[4(N−2)]` |
| Sparse input size | `2s − 2 = N − 3` |
| Dense input size | `s(s−1)` |
| Dense optimal additional triplets | `s²` |
| Dense BUILD additional triplets | `s²(s−1)` |
| Dense additional approximation ratio | `s−1 = (N−3)/2` |

The dense input is exactly the intersection of triplets displayed by the optimal tree and BUILD's tree. The same ratios therefore hold for BUILD local consensus of **two nonbinary input trees**.

## Practical solver

Python 3 with the standard library is sufficient:

```sh
python solver.py examples/two-stars.json
```

Input is a JSON object with a nonempty `triplets` list. Each triplet is `[paired_leaf_1, paired_leaf_2, outgroup]`, with three distinct nonempty string labels. The optional `outgroup` field must agree with every triplet. The solver infers the leaf set from the data, deduplicates unordered pairs, and returns optimal and BUILD trees in Newick format, input size, component sizes, and both objective values. It rejects inputs outside this subclass.

The example has nine leaves and six input triplets. The solver returns an optimum of **28 total / 22 additional** triplets, versus BUILD's **60 total / 54 additional**. The implementation takes expected `O(|R| + N)` time and space with hash tables and unit-cost labels. It does not expand all displayed triplets.

## Files and proof boundary

- `docs/paper.tex` and `docs/paper.pdf`: complete manuscript and proofs.
- `docs/theorem-map.md`: exact finite theorem-to-Lean alignment.
- `docs/sources.md`: original-source audit and prior-result boundaries.
- `lean/CommonOutgroup/`: theorem-free definitions and the proof draft.
- `lean/palomar/CommonOutgroup/`: independent Challenge, matching Solution, Comparator configuration, and official v0.4 metadata.
- `checks/verify.py` and `checks/verification.json`: independent literal-tree enumeration and solver checks.
- `solver.py`: executable exact algorithm for the subclass.

The formal tree model is a finite laminar family of internal descendant clusters containing the full leaf set; leaf singletons are implicit. Display is the actual cluster criterion. Scores count explicit triples, and a separate parity proof identifies the oriented count divided by two with unordered rooted triplets. BUILD is specialized from its standard recursive definition to the connected components of the common-outgroup pair graph; the Lean draft proves the component identities for both families using actual graph paths.

**Lean status: source-reviewed draft, uncompiled.** Library and Solution sources contain no `sorry`, `admit`, or newly declared axioms. The user requested no compilation. No successful Lean kernel, Comparator, NanoDa, or Palomar run is claimed. The standard graph-tree/hierarchy correspondence, runtime analysis, and Python implementation are outside Lean. The known general NP-hardness theorem is cited background, not a new formal hardness claim.

The Palomar challenge imports only Mathlib, with its own verbatim copy of the definitions. Solution imports the library, never the challenge. Both files have identical target statement headers. The pinned toolchain and Mathlib revision are `v4.37.0-rc1`.

## Verification

```sh
python checks/verify.py
python lean/scripts/check_package.py
```

The independent mathematical check passed on **42,226 literal rooted trees**, **28,263 covered input graphs**, **145,476 injection pairs**, and **32 explicit family instances**, plus invalid-input and duplicate-handling checks. It computes true minima by enumerating all nonbinary rooted trees on three through seven labelled leaves. These checks do not stand in for the uniform proof or compilation.

For a later environment with Lean installed, `lake build` in `lean/` builds the configured libraries. `lean/scripts/Audit.lean` records the intended axiom-audit commands; they have not been run.

## Original sources

1. Jansson, Lemence, and Lingas (2012), [The complexity of inferring a minimally resolved phylogenetic supertree](https://doi.org/10.1137/100811489), Section 6, p. 290. This is the original question.
2. Jansson, Rajaby, and Sung (2018), [Minimal phylogenetic supertrees and local consensus trees](https://doi.org/10.3934/medsci.2018.2.181), Sections 1.1, 4, 6, and 8. This gives the definitions, known general complexity results, and BUILD comparison motivating the present obstruction.

The seven-leaf example is credited in those papers to Bryant (1997). The current families extend that example; the draft makes no independently established publication-priority claim.

## Submission archive

[submission/source.tar.gz](submission/source.tar.gz) contains this complete directory,
including the paper, Lean project, Palomar metadata, checks, and [LICENSE](LICENSE).
[submission/SHA256SUMS](submission/SHA256SUMS) records source-file digests;
[submission/source.tar.gz.sha256](submission/source.tar.gz.sha256) records the archive digest.
The archive is prepared for formal replay; compilation and external submission remain pending.

## Credits and license

The-Anh Vu-Le directed this work. OpenAI Codex agents using GPT-6 Astra Pro
developed the argument, Lean draft, manuscript and solver, with independent
agent mathematical and source reviews. Apache-2.0; see [LICENSE](LICENSE).
