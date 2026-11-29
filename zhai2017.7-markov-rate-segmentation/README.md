# Markov-dependent GeoPIP segmentation

**Question:** `zhai2017.7` — make successive segment rate categories dependent while retaining efficient inference, as proposed by [Zhai and Bouchard-Côté (2017)](https://doi.org/10.1093/sysbio/syx033), discussion p. 710.

**Result:** exact likelihood summation and joint MAP segmentation for a **fixed supplied alignment**, with arbitrary finite stochastic category transitions and arbitrarily many empty blocks. A single matrix

`R = (I − (1 − ρ) diag(e) A)⁻¹`

eliminates empty histories for the likelihood. A separate max-product closure eliminates them for joint MAP. The evaluator also computes the posterior mean total number of latent blocks.

Both evaluators require `O(m³ + n m² + n² m)` arithmetic operations after category block tables are supplied, with `O(m² + nm)` additional storage. No irreducibility, stationary initial category distribution, positive transition probabilities, or positive lower bounds on empty masses are required. The formulas include `ρ = 1` and zero-column observations.

**A useful obstruction:** empty segments cannot generally be discarded for MAP in the proposed Markov extension. A normalized one-taxon PIP example with distinct positive Poisson means `(0.01, 0.02, 0.5)` has an empty-containing history that beats every empty-free history. The package proves this universally over the empty-free two-column alternatives.

The optimized object is a **joint category-labelled history**. Maximizing a segmentation after summing its category assignments is a different objective. The original authors already anticipated efficient Markov-category inference, and weighted epsilon elimination is classical. This package supplies the explicit GeoPIP construction, boundary cases, count recurrence, MAP obstruction, implementation, and proof draft; it does not claim a new general elimination technique.

## Deliverables

- [Paper](docs/paper.pdf), [LaTeX source](docs/paper.tex).
- [Lean definitions](lean/MarkovGeoPIP/Defs.lean), [convergence and linear solve](lean/MarkovGeoPIP/Closure.lean), [likelihood recurrence](lean/MarkovGeoPIP/Model.lean), [actual histories](lean/MarkovGeoPIP/Histories.lean), [count moments](lean/MarkovGeoPIP/Moments.lean), [joint MAP](lean/MarkovGeoPIP/MaxProduct.lean), [PIP counterexample](lean/MarkovGeoPIP/Counterexample.lean).
- [Python evaluator](src/markov_geopip.py), [PIP example](src/example.json).
- [Independent checks](checks/verify.py), [recorded results](checks/results.json).
- [Proof coverage](VERIFICATION.md), [source audit](SOURCE_AUDIT.md).
- [Independent Challenge](lean/palomar/MarkovGeoPIP/Challenge.lean), [complete Solution](lean/palomar/MarkovGeoPIP/Solution.lean), [Comparator configuration](lean/palomar/MarkovGeoPIP/comparator.json), [v0.4 metadata](lean/palomar/MarkovGeoPIP/formalization.yaml).
- [Submission instructions](SUBMISSION.md), [local manifest](SUBMISSION.json), [archive builder](checks/package.py).

## Status and scope

This is an **agent-reviewed research and Lean draft**. Its proof development and Solution contain no admitted proofs. Challenge contains 35 intentional theorem placeholders. **No Lean compilation, kernel axiom audit, Comparator run, or Palomar submission occurred.** Technical elaboration errors may remain.

The block input is a normalized probability interface: masses are nonnegative, impossible backward blocks have weight zero, empty masses are position-independent, and each fixed-start row sums to at most one. The row bound follows because different exact prefix lengths are disjoint block outputs. An arbitrary table of independent alignment scores does not necessarily satisfy it.

PIP pruning and its stochastic interpretation are supplied from the cited papers. The development evaluates a given alignment and tree; it does not infer either, establish consistency, or model rate heterotachy across branches. Runtime and executable-refinement claims are outside the Lean proof targets.

## Run

From this directory:

```sh
python3 checks/verify.py
python3 src/markov_geopip.py src/example.json
python3 lean/scripts/package_sources.py --check
python3 checks/package.py
```

The example uses the genuine PIP obstruction and reports approximately:

- Likelihood: `0.0023683348060800553`.
- Posterior mean total blocks: `4.487412267560361`.
- Joint MAP weight: `0.0005748095407015187`.

The returned optimizer has two leading empty blocks followed by a terminal category-3 block. It differs from the particular bridge used in the proof, which is only required to beat every empty-free history.

The default JSON `mode: "table"` accepts `rho`, `alpha`, `transition`, `empty`, and `blocks[a][i][j]`. It uses exact rational arithmetic; fractions can be strings such as `"1/3"`. The `mode: "pip"` adapter accepts per-category `nu`, `empty_column_probability`, and `column_probabilities` obtained from an upstream pruning calculation. This adapter uses floating arithmetic without interval-error guarantees. Individual block masses accumulate in log space; the downstream evaluator uses ordinary floating probabilities and can underflow on demanding inputs. The exact-rational interface remains available for rational tables.

## Later machine verification

Lean and Mathlib are pinned to `v4.37.0-rc1`. The following commands are supplied for later verification and were **not run**:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/MarkovGeoPIP/comparator.json
```

Challenge imports only Mathlib and repeats the full model definitions. Solution contains a statically synchronized copy of all proof modules under the independent Challenge namespace. Replaying the proofs avoids transporting values between independently declared `Model` structures by invalid wrappers.

## Credit and license

The-Anh Vu-Le directed the work; OpenAI Codex prepared this draft. Source models, the proposed category extension, and classical weighted epsilon elimination are credited in the paper and metadata. Separate agents reviewed the mathematics and source correspondence. No human peer review is claimed. Apache-2.0; see [LICENSE](LICENSE).
