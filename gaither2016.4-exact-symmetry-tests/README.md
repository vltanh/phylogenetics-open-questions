# Exact finite-alphabet quartet symmetry tests with linked loci

**Partial — claimed finite results; source-reviewed, uncompiled Lean draft.**

This directory addresses [`gaither2016.4`](https://github.com/vltanh/phylogenetics-open-questions/blob/main/questions.tsv): extending the T-based quartet methods of [Gaither and Kubatko (2016)](https://doi.org/10.1016/j.jtbi.2016.08.013) to binary, amino-acid and codon data. It supplies an exact finite-alphabet calibration of their **raw absolute-difference statistic**, including linked loci. A complete species-tree inference method remains outside its scope.

## Results

For a chosen pair of taxa, let `c_iq` be the number of sites with pattern `q` minus the number with its taxon-swapped pattern in locus `i`, retaining one representative of each pattern pair. The integer statistic is

\[
S=\sum_q\left|\sum_i c_{iq}\right|.
\]

Its frequency version `S / M` is the raw sum inside Gaither–Kubatko's T statistic. Our calibration replaces their subtracted thresholds.

* **Exact validity from actual locus laws.** Independent, possibly heterogeneous loci whose *whole sequences* are invariant under the selected taxon swap give a conservative exact p-value. Arbitrary dependence within loci is allowed. The proof derives joint invariance and averages over the finite group, retaining stabilizers and ties.
* **A useful independent-site algorithm.** For each occupied pattern pair with `r` occurrences, form `F_r(z) = Σ_u binom(r,u) z^{|2u−r|}`. The product is the exact score histogram. Sparse convolution takes `O(M²)` integer arithmetic operations and `O(M)` coefficients, after reading the input, independently of alphabet size. This assumes sites are valid independent randomization units.
* **An exact linked-locus algorithm.** Integer-vector dynamic programming gives the complete histogram in `O(L(d+1) min(2^L,(2M+1)^d))` arithmetic operations, where `d` is the number of occupied contrast coordinates. It is polynomial for each fixed alphabet, with a potentially impractical exponent. The supplied implementation stops explicitly at a resource cap.
* **A sharp complexity boundary.** Actual four-taxon alignments encode `S = 2 × cut size`. Thus determining whether an arbitrary supplied threshold is attainable is NP-complete for variable alphabets, by the standard Simple MAX-CUT result. This is not a claim of #P-hardness or hardness of the p-value at the observed score.
* **A linkage warning with a sharp limit.** With `r` nonzero locus contrasts, `p ≥ 2^(1−r)`; zero contrasts can be removed. Fewer than six informative loci cannot reject at 5% using this nonrandomized test. A single linked locus consisting of repeated copies of a pattern has correct p-value one, while incorrect site permutation produces `2^(1−r)` and can reject with probability one under a valid locus null.

The [paper](docs/paper.pdf) contains the proofs and exact scope. [RESEARCH.md](RESEARCH.md) records the repository and literature audit. Finite-group exact testing, the conditional binomial mechanism and generic sign/L1 matrix-norm hardness are established prior work and are credited explicitly; our scoped contribution is the quartet specialization, linkage-aware implementation and actual-alignment computation/complexity bridge.

## Use

Python 3 and its standard library suffice. Input is an object with a `loci` array: each locus is an array of sites, and each site is an array of four state labels. Labels can be binary values, amino-acid names, codon strings, or any consistently encoded finite alphabet.

```json
{"loci": [[["A", "A", "A", "G"], ["A", "A", "A", "G"]],
          [["A", "A", "G", "A"]]]}
```

```sh
python3 tools/quartet_symmetry.py examples/linked_repetition.json
python3 tools/quartet_symmetry.py examples/linked_repetition.json --units sites
python3 tools/quartet_symmetry.py examples/codon.json --swap 2 3
```

The first example gives locus p-value `1`; the second, deliberately using the stronger site assumption, gives `1/16`. The output includes the integer score, frequency score, histogram, numerator, denominator and exact rational tail probability. The default swaps taxon positions `2` and `3` (zero-based) within each entire locus. `--all-pairs` returns six separate tests; these are not automatically family-wise adjusted or assembled into a tree. `--threshold T` returns an arbitrary histogram tail and marks it as distinct from an observed p-value. No result is approximated.

## Proof and verification status

The Lean project is pinned to Lean/Mathlib `v4.37.0-rc1`. The source starts with actual finite site patterns and alignment laws. Full proof terms are supplied for all targets; the library and Solution contain no `sorry`, `admit`, or custom axioms. **Lean was not compiled.** API/source review, mathematical review, finite exhaustive comparisons and schema checks are the completed verification activities; kernel checking, the prospective axiom audit and Comparator/NanoDa have not been run. See [VERIFICATION.md](VERIFICATION.md).

The independent [Challenge](lean/palomar/LocusSymmetry/Challenge.lean) imports Mathlib alone and copies the shared definitions literally. Its intentional proof holes state the targets. The [Solution](lean/palomar/LocusSymmetry/Solution.lean) restates all 24 target signatures literally and proves them through the library. The [paper correspondence](PAPER_LEAN_MAP.md) separates finite formal statements from the external model and complexity consequences.

```sh
python3 checks/verify.py
python3 checks/independent_review.py
python3 checks/audit_sources.py
python3 lean/scripts/sync_targets.py --check
```

Prospective commands, **not executed in this submission**:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/LocusSymmetry/comparator.json
```

## Palomar package

[SUBMISSION.md](SUBMISSION.md) records the project path, targets and submission status. Metadata follows the official `formalization.yaml` v0.4 schema. The package is prepared for submission as a **draft**, not represented as a compiled accepted submission. `checks/package.py` creates a deterministic archive with a per-file SHA-256 manifest; no submission has been sent.

The layout follows `fischer2025-perfect.3-fixing-taxon-extremum`: `docs/paper.tex` and PDF; `lean/LocusSymmetry/` proof modules; `lean/palomar/LocusSymmetry/` Challenge, Solution, metadata and Comparator configuration; `lean/scripts/` prospective audit and literal-signature synchronization; `checks/` executable verification; `tools/` exact CLI; and `examples/` working inputs.

## Remaining work and credits

Power, consistency under particular substitution models, root selection among compatible nulls, and a justified tree-assembly procedure remain unresolved here. A nonclocklike coalescent model does not automatically satisfy the chosen swap null. The linked-locus algorithm can be expensive for large occupied alphabets.

The user directed question selection, parallel research and packaging. OpenAI Codex (GPT-6 Astra Pro) wrote the draft, Lean source and executable implementation; separate collaborating agents reviewed the mathematics, source APIs and actual-alignment enumeration. No external author has endorsed the result, and no human review is claimed. Apache-2.0; see [LICENSE](LICENSE).
