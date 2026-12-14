# Universal hosts for agreement subtrees

[Question](../../../questions/habib2024.7.json) · [Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Lean statements](lean/palomar/UniversalFive/Solution.lean)

A single unrooted binary tree must share a restriction on k labels with every binary tree on the same labels. Habib et al. ask for the least order n(k) of such a tree in their [Conclusions, page 19](https://doi.org/10.1186/s12862-024-02309-z).

A binary tree guarantees five-label agreement against every opponent exactly when it contains a listed minimal shape. The first such host has eleven leaves. Every tree qualifies from thirteen leaves onwards. The same criterion on each restricted host handles arbitrary gene label sets. Every seventeen-leaf tree admits an opponent avoiding six-leaf agreement, hence n(6) ≥ 18.

For k at least four the minimum host order n(k) is at most D(k−3,k−2)+2 for Delannoy numbers D, in particular n(6) ≤ 131. If n admits a k-universal host, then binomial(n,k) > (2k−5)!! and k^m < n^80 whenever m = ⌈log₂⌈log₂ n⌉⌉ is at least 28. In particular n(k) eventually exceeds every fixed power of k. Optimizing the scale bound gives liminf ln n(k)/(ln k ln ln k) ≥ 1.

The exact values for k ≥ 6 and the asymptotic order remain open. Markin’s [extremal agreement theorem](https://doi.org/10.1016/j.dam.2020.07.007) concerns the minimum over pairs. The lower bound here constructs an opponent for every given host.

## Finite evidence

The [frontier table](checks/cases.json) lists host edge sets and negative witnesses. The [verifier](checks/verify.py) regenerates every shape, checks the deletion criterion, compares all labelled quartets of the positive cases with the Lean masks, and reconstructs the formulas named by the [receipts](checks/proof-receipts.txt). The [edge insertion search](checks/avoid.cpp) enumerates avoiding opponents independently of the quartet encoding. The [six-leaf check](checks/six.py) decodes explicit opponents for every seventeen-leaf shape.

## Formal scope

Lean proves the restriction, gene and avoidance equivalences for binary quartet profiles. The classification, minimality, thresholds and restricted gene criterion use FiveData or SixData. The executable enumeration, refutations and graph interpretation are outside Lean. The unconditional assertions in EnumerationGoals are proposition definitions.

Lean proves the strict counting inequality and its incidence refinement, the finite scale bound, the explicit power bound and superpolynomial growth. It proves the Delannoy upper bound and the integer exponential estimates. The leading logarithmic coefficient and real-valued Delannoy estimate are analytic consequences in the paper.

[Definitions](lean/UniversalFive/Defs.lean) · [Finite reductions](lean/UniversalFive/Classification.lean) · [Unconditional enumeration goals](lean/UniversalFive/Results.lean) · [Comparator configuration](lean/palomar/UniversalFive/comparator.json)

| Declaration | Manuscript |
|---|---|
| `restriction_upward` | Lemma 1, lifting through a restriction |
| `gene_iff` | Corollary 3, gene-wise equivalence for any agreement size |
| `avoidance_iff` | Theorem 2, equivalence to absence of a quartet avoidance witness |
| `listed_from_data` | Theorem 2, listed minimality from FiveData |
| `first_from_data` | Theorem 2, selected threshold from FiveData |
| `all_from_data` | Theorem 2, all-host threshold from FiveData |
| `classification_from_data` | Theorem 2, restriction criterion from FiveData |
| `terrace_from_data` | Corollary 3, arbitrary gene sets from FiveData |
| `six_from_data` | Theorem 2, lower bound from SixData |
| `incidence` | Proposition 4, incidence bound |
| `counting_lower` | Proposition 4, strict counting bound |
| `scale_bound` | Theorem 5, arbitrary scales and budgets |
| `power_bound` | Corollary 6, explicit integer bound |
| `superpolynomial` | Corollary 6, eventual domination of each fixed power |
| `delannoy_le` | Theorem 7, integer estimate |
| `host_upper` | Theorem 7, Delannoy bound |
| `caterpillar_upper` | Theorem 7, exponential corollary |

## Reproduction

Use Python 3.10 or later, a C++17 compiler, [DRAT-trim](https://github.com/marijnheule/drat-trim/tree/2e3b2dc0ecf938addbd779d42877b6ed69d9a985) on the executable path and a disk-backed directory for proof replay. Run from the package root.

```sh
work="$HOME/.local/state/agent-scratch/universal-five"
mkdir -p "$work"
c++ -O3 -std=c++17 checks/avoid.cpp -o "$work/avoid"
python3 -B checks/verify.py --enumerator "$work/avoid" --drat-trim "$(command -v drat-trim)" --scratch "$work/replay"
python3 -B checks/six.py
cd lean
python3 -B scripts/sync_challenge_defs.py --check
lake build
lake env lean scripts/Audit.lean
```
