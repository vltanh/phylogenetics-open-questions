# Exact counting of one-component normal networks

**Question:** `cardona2020.3`, Cardona and Zhang, *Counting and enumerating tree-child networks and their subclasses*, JCSS 114 (2020), 84–104, [doi:10.1016/j.jcss.2020.06.001](https://doi.org/10.1016/j.jcss.2020.06.001), Section 5.4.

**Result:** an exact three-parameter binomial recurrence and a verified Lean arithmetic evaluator for **every number of taxa and reticulations**. The formal objects are canonical normal marked cores. Their interpretation as network isomorphism classes uses the explicitly cited external folding/unfolding representation described below.

## General recurrence

Let `F(o,s,d)` count normal cores on fixed labels with `o` ordinary leaves, `s` marks occurring once and `d` marks occurring twice. Single and double label sets are disjoint. Lean proves that the count depends only on these three cardinalities, after arbitrary label permutations and canonicalization.

With `q = d-l-r`,

\[
\begin{aligned}
F(o,s,d)={}&[o=1,s=d=0]+sF(o,s-1,d)\\
&+\sum_{a=1}^{o-1}\sum_{b=0}^{s}\sum_{l=0}^{d}\sum_{r=0}^{d-l}
\binom{o-1}{a-1}\binom sb\binom dl\binom{d-l}r\\
&\qquad\cdot F(a,b+q,l)F(o-a,s-b+q,r).
\end{aligned}
\]

The boundary is `F(0,s,d)=0`; the single-mark term is zero when `s=0`. The all-taxon answer is

\[
N(n,k)=\binom nk F(n-k,0,k).
\]

The root cases form a disjoint decomposition. At a fork, the left ordinary set contains the least label. A double mark occurs twice on the left, twice on the right, or once on each side. Explicit inverse maps prove that these choices count every submultiset exactly once. Grouping the choices by cardinality gives the four binomial factors.

The Lean function `scalarNetworkCount n k` computes this answer. Its correctness theorem compares the output with an **independently defined finite set cardinality**; neither the object count nor `scalarCount` is defined by the desired recurrence.

## Extremal structure

For `k=n-2`, choosing the two ordinary labels `a<b` leaves exactly two chains. Each chain is an independent permutation of the reticulation labels, and the pair is unique. Thus

\[
N(n,n-2)=\binom n2\bigl((n-2)!\bigr)^2.
\]

| Taxa | Reticulations | Count |
|---:|---:|---:|
| 4 | 1 | 48 |
| 5 | 2 | 1,140 |
| 6 | 3 | 39,600 |
| 8 | 4 | 208,787,040 |
| 8 | 6 | 14,515,200 |

The extremal bijection also gives direct enumeration and uniform sampling by choosing an ordinary pair and two permutations. Probability and machine-cost models are not formalized.

## Exact formal scope

The proof covers normality as absence of comparable equal marks; unique canonical representatives of unordered cores; exhaustive independent specification; extremal classification and count; arbitrary-multiplicity labelled recurrence; relabelling invariance; cardinality compression; binomial coefficients for all leaf and mark splits; the full scalar recurrence; and correctness of both labelled and scalar arithmetic evaluators. Sufficient recursion fuel is proved, including all degenerate and out-of-range cases.

The network interpretation uses Gunawan–Rathin–Zhang, [arXiv:1812.08569](https://arxiv.org/abs/1812.08569), Theorem 2, with equations (1)–(2), restricted to tree-child networks. Zhang's [arXiv:2611.16186](https://arxiv.org/abs/2611.16186), Theorem 3.1, restates the representation. Paper Section 2 spells out the restriction and inverse. **This graph-to-core bridge is external mathematics, not an assumed Lean axiom or a claimed directed-graph formalization.**

The executable Lean evaluator uses recursive finite sums. The Python implementation memoizes the same scalar recurrence using exact integers. Lean verifies the reference evaluator's numerical correctness and termination; it does not verify Python's execution or memoization cost.

## Deliverables

- [Draft paper](docs/paper.pdf) and [TeX source](docs/paper.tex): proofs, alignment and references.
- [Lean source](lean/OneComponentNormal): independent specifications and proofs.
- [Scalar recurrence](lean/OneComponentNormal/Scalar.lean) and [verified evaluator](lean/OneComponentNormal/ScalarDP.lean).
- [Palomar package](lean/palomar/OneComponentNormal): 18-target Challenge, Solution, Comparator configuration and metadata.
- [Scalar implementation and independent checks](checks/verify.py), [separate labelled evaluator](checks/labelled_dp.py), [check results](checks/results.json).
- [Recorded computation](checks/benchmark.json): exact `n=20,k=5` result using 295 scalar states.
- [Continuation notes](docs/recurrence-notes.md): completed proof milestones and remaining directions.

## Verification and reproduction

Lean and Mathlib are pinned to `v4.37.0-rc1`. The library and Solution contain no `sorry`, custom axiom or `native_decide`. The statement-only Challenge deliberately contains placeholders and imports no project theorem. The strict audit permits only `propext`, `Classical.choice` and `Quot.sound`.

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python3 scripts/sync_challenge.py --check
export PATH="$(dirname "$(elan which lean)"):${PATH}"
lake comparator --config=palomar/OneComponentNormal/comparator.json --json
```

[CI run 46281454176, network job](https://github.com/vltanh/phylogenetics-open-questions/actions/runs/46281454176/job/141404443359) verifies source commit [7939169](https://github.com/vltanh/phylogenetics-open-questions/commit/7939169b9e22825904d0484f037cbe88f5e157f7). The normal pinned build, strict audit of **534 library and Solution declarations**, exact statement alignment, independent checks and executable scalar examples all pass. The clean sandboxed Comparator accepts **all 18 targets**, with successful Lean and NanoDa proof checks. The complete machine-readable report is in [ci-verification.json](lean/palomar/OneComponentNormal/ci-verification.json).

From this directory:

```sh
python3 checks/verify.py
python3 checks/verify.py --json
python3 checks/verify.py --count 20 10
python3 checks/labelled_dp.py 8 4
```

The checks compare both recurrences with independent insertion on 29 profiles, test relabelled profiles, and compare 27 all-taxon profiles through six taxa. They separately classify all extremal cores through four reticulations, fold all 618 into directed graphs, and verify degrees, acyclicity, tree-child and one-component conditions, and absence of shortcuts. These finite checks supplement the unrestricted Lean theorems.

## Provenance and remaining work

The initial package proved the extremal row. The continuation proves the whole labelled decomposition, relabelling invariance, cardinality compression, scalar recurrence and total reference evaluator. Formal directed-graph conversion, verified memoization and machine-cost analysis remain future work.

The literature check included Cardona–Zhang (2020), Zhang (2019), Fuchs–Huang–Yu (2022), Fuchs–Steel (2025), and Zhang's November 2026 preprint. The latter counts unrestricted one-component networks without the normality condition. No author endorsement or independent human novelty assessment has been obtained.

OpenAI Codex research agents prepared the argument, Lean, checks and manuscript. The package is ready for repository review and Palomar submission; it has not been submitted to Palomar.
