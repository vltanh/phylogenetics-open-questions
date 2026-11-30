# Strict binary MP–ML conflict under bounded no common mechanism

**Question:** [`fischer2010.1`](../questions.tsv), Fischer and Thatte (2010): can binary maximum parsimony and bounded no-common-mechanism maximum likelihood make strictly conflicting choices?

**Draft result:** yes. A seven-site, five-taxon binary alignment has a unique MP tree, while an explicit parameter assignment on another tree beats every admissible parameter assignment on that MP tree. The argument works uniformly for every `0 < u < 1 − 1/√2`, with a suitable number of repeated sites. It includes all 26 binary and unresolved five-taxon topologies.

## Construction

Let `χij` have state 1 on taxa `i,j` and 0 elsewhere. Use

```
S_N = (χ12, χ14, χ24)^N χ34,       N ≥ 1.
```

The unique MP tree `T0` has cherries `12,34` and middle leaf `5`; its parsimony score is `5N+1`. The witness tree `T1` has cherries `12,35` and middle leaf `4`.

For upper bound `u` on every edge change probability, write

```
A = u/2,    B = u²/2,    D = u²(1−u)²,    c = 2(1−u)².
```

The exact maximum likelihood on `T0` is `U_N = (ABB)^N A`. Explicit independent site parameters on `T1` attain `W_N = (ADD)^N D`, giving

```
W_N / U_N = u c^(2N+1).
```

Whenever this ratio exceeds one, the unique MP tree cannot maximize likelihood. Since `c > 1` throughout the stated interval, such an `N` always exists. The proof allows **separate parameters for every copy of every column**.

At `u = 1/8`, take `N = 2`. The seven columns are `χ12, χ14, χ24, χ12, χ14, χ24, χ34`.

| Quantity | Exact value |
| --- | ---: |
| MP score of `T0` | 11 |
| MP score of `T1` | 12 |
| Maximum likelihood on `T0` | `1/1099511627776` |
| Attained likelihood on `T1` | `282475249/295147905179352825856` |
| Likelihood ratio | `282475249/268435456 > 1` |

This answers the existence question; seven-site minimality is not claimed. The separate question `fischer2010.2` about bounds arbitrarily close to `1/2` remains open here.

## Construct an alignment for a chosen bound

The exact constructor finds the smallest `N ≥ 1` **within this proved family**, using doubling and binary search with integer comparisons:

```sh
python3 checks/construct.py --u 1/8
python3 checks/construct.py --u 1/4 --output witness.json --fasta witness.fasta
```

It returns the alignment, multiplicities, trees, scores and exact likelihood ratio. The two examples require 7 and 19 sites, respectively. Inputs must satisfy `0 < u ≤ 1/2` and `2(1−u)² > 1`; no floating-point threshold or logarithm is used.

## Paper and Lean correspondence

- [Draft paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Definitions](lean/BinaryNCM/Defs.lean): explicit transition probabilities, 26 topologies, hidden assignments, independent column parameters.
- [Probability bounds](lean/BinaryNCM/Bounds.lean): continuous-cube bounds, multiplied across independently parameterized sites.
- [Main proofs](lean/BinaryNCM/Main.lean): unique MP, exact attainment, likelihood ratio, uniform interval and seven-site case.

| Paper | Lean declaration(s) |
| --- | --- |
| Theorem 1 | `unique_mp` |
| Theorem 2 | `mp_likelihood_upper`, `mp_attainment` |
| Theorem 3 | `witness_admissible`, `witness_likelihood`, `ratio_identity`, `ratio_power` |
| Theorem 4 | `strict_conflict`, `exists_conflicting_length`, `uniform_conflict` |
| Theorem 5 | `seven_site_conflict`, `seven_site_values` |

The finite topology representation includes the star and every one-cherry tree. Contractions force equal hidden states; they are not silently omitted. The parsimony certificate evaluates actual extension scores rather than assuming a cherry score table. No general graph-isomorphism classification is formalized; the paper explains the canonical representation of all 26 five-taxon phylogenies.

## Verification status

**Source-audited, uncompiled Lean draft.** Lean compilation was not requested and has not been run. Neither the kernel axiom audit nor Comparator/NanoDa has been run. The package must pass those checks before it is described as machine verified.

Completed:

- All eight Challenge and Solution theorem statements match the library statements exactly after whitespace normalization.
- The library and Solution contain no `sorry`, `admit`, custom axioms or `native_decide`; intentional theorem holes occur only in Challenge.
- [Independent exact enumeration](checks/verify.py) checks all 26 topologies, their hidden assignments and every likelihood corner at `u = 1/8`, using rational arithmetic. It confirms the seven-site witness. The [recorded output](checks/exact-report.json) also finds `T1` uniquely ML at this bound; this extra uniqueness is not asserted by the Lean main theorem.
- A separate research agent independently reproduced the 26-topology result.

```sh
python3 checks/verify.py
python3 checks/static_audit.py
```

The independent corner search is finite evidence for the rational witness. The uniform result in `u` uses symbolic pruning inequalities and an Archimedean argument in the Lean draft.

## Palomar package

The prepared submission layout is [lean/palomar/BinaryNCM/](lean/palomar/BinaryNCM/), containing Challenge, Solution, Comparator configuration and `formalization.yaml`. The project path is `fischer2010.1-binary-ncm-conflict/lean`.

Lean and Mathlib are pinned to `v4.37.0-rc1`, with the reference package's exact dependency manifest. To perform the still-pending formal checks:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/BinaryNCM/comparator.json
```

The Comparator configuration permits only `propext`, `Quot.sound` and `Classical.choice`. A successful runtime axiom report is still required.

To regenerate the paper:

```sh
cd docs
latexmk -pdf paper.tex
```

## Prior work and remaining work

[Fischer and Thatte (2010)](https://doi.org/10.1007/s11538-009-9446-2), also [arXiv:0808.3609v2](https://arxiv.org/abs/0808.3609), give the bounded model and explicitly distinguish differing sets of optima from strict conflict for binary characters. Their displayed binary example does not establish the strict-conflict result proved here. [Tuffley and Steel (1997)](https://doi.org/10.1007/BF02459467) prove MP–ML equivalence in the unrestricted NCM model. Targeted literature searches found no subsequent answer to this precise bounded binary question; this is not a claim of an exhaustive novelty review.

See [NEXT_WORK.md](NEXT_WORK.md) for the exact remaining scope. This directory does not claim statistical inconsistency, a near-`1/2` counterexample, seven-site minimality, or a machine-checked Lean proof.

## Credits

The-Anh Vu-Le directed the research. OpenAI Codex with parallel research agents developed the construction, mathematical proof, Lean draft and independent checks. No author of the source paper has been contacted.

Apache-2.0; see the repository [license](../LICENSE).
