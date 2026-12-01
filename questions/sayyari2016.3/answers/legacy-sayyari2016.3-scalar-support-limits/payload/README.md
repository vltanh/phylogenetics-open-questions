# Exact local posterior bounds from scalar quartet supports

A partial theoretical advance on [question `sayyari2016.3`](https://github.com/vltanh/phylogenetics-open-questions/blob/main/questions.tsv), the 2016 proposal to incorporate gene-tree uncertainty into local species-tree posterior support.

**Result.** When independent loci all call the same quartet topology and the coalescent branch length is known, calibrated scalar gene supports determine a sharp interval of possible exact local posteriors. The conservative endpoint has a closed product formula. The optimistic endpoint is attained by allocating each locus's unreported alternative probabilities to interval endpoints. Its exact threshold problem is NP-complete, even if every called support is at least 99%, or any other fixed cutoff below one. The package includes an exact rational meet-in-the-middle solver and explicit attaining full-vector completions.

**Status.** AI-assisted research draft, mathematically and Lean-source reviewed. All proof bodies are supplied without deliberate admissions or new axioms. Lean elaboration, kernel checking, the axiom audit, Palomar Comparator, and NanoDa have **not** been run, as requested. The independent Challenge intentionally contains target placeholders. This is a submission-ready source package, not a claim of machine verification or external acceptance.

## Scope and relation to prior work

The input supports are normalized likelihood coordinates, or Bayesian gene-topology posteriors obtained with a uniform reference topology prior and a fixed topology-only observation kernel. Arbitrary bootstrap and SH-like supports need not satisfy this model. There is one quartet per independent locus and a known positive branch length. Every locus calls topology zero, allowing ties; the range theorem covers every support in `[1/3,1]`. The hardness construction has a unique called maximum.

Weighting itself was already implemented by wASTRAL (Zhang and Mirarab, 2022), and the marginalized full-vector likelihood appears in QuCo (Rabiee and Mirarab, 2022). They are explicitly credited. The new contribution is the exact information retained by scalar compression, the sharp range, and its computational boundary. This package does not claim hardness of wASTRAL, of inference from full likelihood vectors, or of useful approximations. See [docs/SCOPE.md](docs/SCOPE.md) and [docs/SOURCES.md](docs/SOURCES.md).

## Main formulas

Write `u = 1 − exp(−d) ∈ (0,1)`, and let a reported scalar support be `s_i`. Define

- `l_i = max(0, 1 − 2s_i)`, `h_i = min(s_i, 1 − s_i)`;
- `B_i = 1 − u + 3u l_i`, `a_i = (1 − u + 3u h_i) / B_i ≥ 1`;
- `C = ∏_i (1 − u + 3u s_i) / B_i` and `P = ∏_i a_i`.

The sharp minimum posterior is `C/(C+P+1)`. The sharp maximum is

`C / (C + min_I (∏_{i∈I} a_i + ∏_{i∉I} a_i))`.

The universal optimistic bound `C/(C+2√P)` is attained exactly when the factors admit an equal-product partition. Every real completion reaching any threshold can be replaced by a binary completion reaching that threshold. Thus the continuous problem has finite certificates.

For `u=1/2` and two scalar supports `3/4`, the exact interval is `[169/234,169/225]`. Two full-vector profiles attain the endpoints despite identical called topologies and scalar reports. The remaining alternative allocation contains information that scalar weighting has discarded.

## Files

| Path | Purpose |
| --- | --- |
| `docs/paper.tex`, `docs/paper.pdf` | Complete draft paper, assumptions, proofs, references and correspondence table |
| `lean/ScalarSupport/` | Modular proof draft: products, range, observation model and all feasible scalar intervals |
| `lean/palomar/ScalarSupport/Challenge.lean` | Independent statements, importing only Mathlib |
| `lean/palomar/ScalarSupport/Solution.lean` | Complete standalone proof draft, importing only Mathlib |
| `lean/palomar/ScalarSupport/comparator.json` | 28 targets with only standard Lean axioms permitted |
| `lean/palomar/ScalarSupport/formalization.yaml` | Palomar metadata, explicit uncompiled status and scope |
| `lean/scripts/Audit.lean` | Future transitive axiom audit of every public source declaration |
| `checks/posterior.py` | Exact full-vector posterior, scalar bounds, witnesses and rational reduction |
| `checks/verify.py`, `checks/verification.json` | Independent exact finite checks and results |
| `checks/source_audit.py` | Source synchronization, admission, schema and pin audit; never invokes Lean |
| `submission.zip`, `MANIFEST.sha256` | Reproducible complete submission bundle and file hashes |
| `SUBMISSION.md` | Submission coordinates and pending machine-check gates |

## Run the exact implementation

From this directory, using Python 3.10 or later:

```sh
python checks/posterior.py checks/example.json
python checks/verify.py
python checks/source_audit.py
python checks/package.py
```

The numerical implementation and its verification use only the Python standard library. The source audit additionally uses PyYAML and jsonschema for the official metadata schema. Input JSON uses rational strings, for example:

```json
{"signal": "1/2", "supports": ["3/4", "3/4"]}
```

Full-vector mode accepts `"vectors": [["3/4","1/4","0"], ...]` in place of `"supports"`. Reduction mode accepts `{"product_partition": [2,3,6], "cutoff_denominator": 100}`. The implementation uses exact fractions and squared comparisons, not floating-point square roots. Its optimistic solver uses `O(n 2^(n/2))` rational operations/comparisons and `O(2^(n/2))` stored products; bit costs are charged separately.

## Formal correspondence and verification boundary

The paper and source use the same finite indexed-locus model, literal three-state MSC quartet probabilities, observation likelihoods, products and rational posterior. A binary observation channel proves every likelihood vector used in the reduction is a legitimate observation under the stated reference model. No theorem assumes the target posterior formula or the existence of a minimizing vertex.

The source directly proves the feasible-interval characterization, posterior change of variables, product bounds, coordinate rounding, finite maximum, posterior threshold certificate, explicit high-support valid instances, and Product Partition equivalence. The paper supplies the conventional NP membership and polynomial encoding deductions using the published NP-completeness of Product Partition; Turing machines and program runtime are not modeled in Lean. The Python implementation is independently checked, not extracted from Lean.

Pinned versions are Lean `v4.37.0-rc1` and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Proof APIs were inspected in that exact Mathlib source. Challenge and Solution are generated independently from the same literal definitions and theorem headers; they do not import each other or the proof library, and must not be co-imported. See [docs/REVIEW.md](docs/REVIEW.md).

## Attribution

The-Anh Vu-Le directed the research request. OpenAI Codex developed the draft mathematics, Lean source, exact implementation and package. No independent human review or external submission is claimed. This directory follows the repository's `fischer2025-perfect.3-fixing-taxon-extremum` layout and Apache-2.0 license.
