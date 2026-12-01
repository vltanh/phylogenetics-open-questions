# Consensus pruning need not sample a phylogenetic posterior

This directory addresses catalogue question **`lemmon2002.2`**, the conjecture that infinitely many interacting metaGA populations recover a phylogenetic posterior. It gives an exact counterexample for specified settings of the mathematical algorithm of [Lemmon and Milinkovitch (2002)](https://doi.org/10.1073/pnas.162224399), together with a draft paper, matching Lean proof drafts, independent exact checks, and a Palomar submission package.

For a four-taxon, one-site Jukes–Cantor alignment `AACC`, the terminal topology law with `P` populations is

\[
\nu_P=(1-q_1^P-q_2^P,\ q_1^P,\ q_2^P),
\]

where `q` is the independent initial best-tree law. It converges to a point mass on the best topology. Under uniform topology priors and independent uniform edge-fidelity priors, the actual Bayesian posterior is `(31,11,11)/53`. The total variation error therefore tends to **22/53**. With two independent uniform starting trees per population, `q=(5,2,2)/9`, and for every `P ≥ 2` the exact error is

\[
\frac{22}{53}-2\left(\frac29\right)^P.
\]

Thus adding populations strictly increases the error in this example. Proper, full-dimensional box priors give a sharp supremum of **2/3** for the limiting error in the symmetric one-site family.

## Scope

The regime uses two individuals per population, improve selection, one retained unmutated elite, one mutable copy, NNI only, and equal positive edge fidelities. Branch-length mutations, recombination, and dynamic operators are disabled. Strict consensus pruning uses the original GA-decides stopping semantics; probability consensus pruning uses the fixed-generation option followed by the long-run limit. The one-generation kernel is derived from the selection and mutation instructions in the [2002 supplement](https://previouslife.lanevol.org/LANE/publications_files/Lemmon_Milinkovith_PNAS_2002_SuppMat.pdf), pp. 1–3.

This is a counterexample to a universal posterior interpretation for those mathematical settings. It is not a claim about every MetaPIGA preset. Equal initial pendant-edge lengths are an explicit mathematical initialization; the released software interface for entering them has not been verified. Other selection rules, heterogeneous branches, branch mutation, and adaptive early stopping remain open here. The exponential-length/uniform-fidelity change of variable is explained in the paper; the Lean integrals are directly over fidelities.

## Deliverables and verification status

- [Paper PDF](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Lean development](lean/ConsensusPosterior/Main.lean), pinned to Lean/Mathlib `v4.37.0-rc1`.
- [Independent Challenge](lean/palomar/ConsensusPosterior/Challenge.lean), [Solution](lean/palomar/ConsensusPosterior/Solution.lean), [Comparator configuration](lean/palomar/ConsensusPosterior/comparator.json), and [v0.4 metadata](lean/palomar/ConsensusPosterior/formalization.yaml).
- [Exact rational checks](checks/verify.py), with [5,608 passing assertions](checks/verification.json).
- [Research and source log](docs/RESEARCH.md), [verification record](docs/VERIFICATION.md), and [submission instructions](SUBMISSION.md).
- [Standalone submission archive](submission/palomar-submission.zip), containing the paper, source, checks, metadata, pinned project, and license.

**The Lean drafts have been source-reviewed and have not been compiled.** No kernel-validation result, runtime axiom-audit result, Comparator result, NanoDa result, human line-by-line review, MetaPIGA execution, or Palomar acceptance is claimed. The 27 Challenge targets have intentional holes; the substantive library and Solution contain no `sorry`, `admit`, custom `axiom`, or `native_decide`. Definition copies and theorem signatures are checked byte for byte by the synchronization script.

## Paper–Lean correspondence

| Paper result | Principal declarations |
| --- | --- |
| Proposition 2.1: actual JC probabilities and strict ordering | `good_formula`, `bad_formula`, `likelihood_gap`, `likelihood_order`, `exact_likelihoods` |
| Proposition 2.2: five-dimensional integration and box priors | `raw_integrated_posterior`, `raw_box_evidence_eq`, `raw_box_eq_pruning`, `mean_transition_on`, `posterior_between`, `posterior_saturation_limit` |
| Theorem 3.1: finite-kernel absorption and geometric tail | `kernel_sum`, `kernel_hit_bad`, `kernel_drift`, `mixed_mass_bound`, `absorption_limit` |
| Corollary 3.2: strict/probability CP and population limit | `strict_terminal`, `probability_terminal`, `strict_tail`, `population_limit` |
| Proposition 3.3: two-draw initialization | `pair_initial_formula` |
| Theorem 4.1: exact and limiting error; monotonicity | `total_variation_limit`, `finite_error`, `error_increases` |
| Theorem 4.2: sharp limiting boundary | `symmetric_tv_limit`, `posterior_between`, `saturation_error_limit` |

The formal development includes actual finite kernels, stochasticity, iterated laws, absorption limits, and all five nested prior integrals. It does not assume the terminal law or define the prior evidence solely as an already-factorized expression.

## Reproduction

The following checks require Python, not Lean compilation:

```sh
python3 checks/verify.py
python3 lean/scripts/sync_palomar.py --check
python3 checks/package.py --check
```

The package script also checks metadata against a bundled copy of the public v0.4 schema when `jsonschema` and PyYAML are installed. Future kernel/Comparator commands are documented in [SUBMISSION.md](SUBMISSION.md); they have not been run for this draft. Rebuild the paper with `pdflatex -interaction=nonstopmode -halt-on-error paper.tex` twice from `docs/`.

## Layout and credits

The layout follows `fischer2025-perfect.3-fixing-taxon-extremum`: paper under `docs/`, checks under `checks/`, the Lean library and independent Palomar files under `lean/`. `Defs` specifies likelihoods, integrals, and dynamics; `Likelihood` proves the polynomial and posterior calculations; `Integral` connects the full integrals to edge means; `Probability` proves the finite-kernel absorption theorem; `Main` specializes the rates and proves the posterior errors.

The user directed the research. OpenAI Codex developed the mathematical argument, draft Lean proofs, paper, and checks; another agent reviewed the scope, mathematical reduction, and formal source. Earlier warnings that genetic-algorithm output need not be posterior samples are credited in the paper. Historical novelty has not been exhaustively certified. Apache-2.0; see the included [LICENSE](LICENSE).
