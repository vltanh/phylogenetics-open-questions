# A three-sequence obstruction to least-cut trace heuristics

**Question:** `kececioglu1993.5` (1993). **Status:** partial result; manually reviewed Lean draft, **not compiled**.

The precise least-cut source policy studied here has no constant approximation
factor. This remains true with exactly three sequences, a forest matching graph
of maximum degree two, pairwise-compatible input, weights `{1,2}`, and the better
of forward and reverse runs. The policy's value is `4`; the optimum is
`max(4,n+2)` for arbitrarily large `n`.

## Construction and stronger weighted result

The rows are

- `a₀ ... aₙ₋₁ x A`
- `B y b₀ ... bₙ₋₁`
- `C`

The only edges are `aᵢ—bᵢ` with weight `pᵢ`, `A—C` with weight `a`, and `B—C`
with weight `b`. The spacers `x,y` are isolated.

The exact optimum over **actual order-preserving column assignments** is

`max(a+b, sum(pᵢ)+max(a,b))`.

If every `pᵢ < min(a,b)`, each good left endpoint is discarded before the anchors
are exposed together. The policy then retains the two anchors, for score `a+b`.
The three explicit alignments in `Defs.lean` prove the upper bound is attained.

## Which policy is ruled out?

Kececioglu's Section 4.2 chooses a minimum-cut column inside a chosen source SCC.
The choice between several source SCCs is not specified. We analyze the
**least-cut source choice**: consider all source SCCs and select the candidate
column with the smallest immediate destroyed edge weight. This is an admissible
implementation of the source rule.

The source's immediate-successor convention and the full-row-order convention
used in Fauster's 2004 implementation are distinguished explicitly:

| Convention | Source structure while goods are discarded | Proved scope |
| --- | --- | --- |
| Immediate successor | Two isolated source components; the spacers ensure there are no arcs. | Least-cut source choice fails. Different source policies remain open. |
| Full row order | The two components are mutually reachable, giving one source SCC. | Every tie choice within the stated minimum-cut rule fails. |

The four connected candidate columns have cut weights `pᵢ, b, a+b, a`; the
minimum is strict. Reversing the rows swaps `a,b` and reverses the good-weight
list, so the same obstruction defeats choosing the better direction.

This does **not** settle the broader question `kececioglu1993.4`, rule out every
simple variant, or establish an inapproximability theorem for the optimization
problem itself. Selecting the anchor component first under immediate successors
can attain the optimum on this family.

## Paper, Lean and Palomar layout

- `docs/paper.tex` and `docs/paper.pdf`: complete draft proof and scope discussion.
- `lean/TraceCut/Defs.lean`: theorem-free problem data, concrete edges, ranks,
  source relations, cut objective and executable prefix policy.
- `lean/TraceCut/Optimum.lean`: exact attained optimum and unbounded-ratio family.
- `lean/TraceCut/Greedy.lean`: literal frontier-cut calculations, source-graph
  certificates, unique decisions, recursive prefix, anchor completion.
- `lean/TraceCut/Structure.lean`: increasing pairwise matching and degree certificates.
- `lean/palomar/TraceCut/`: independent Challenge, matching Solution, Comparator
  configuration, and v0.4 metadata.
- `checks/verify.py`: independent full alignment DP and actual source-SCC greedy implementation.

All numbered paper results have a declaration map in the manuscript. The Lean
draft certifies the complete family-specific phase calculations, the recursive
burn prefix, the final anchor cut, and the resulting rank assignment's score.
The paper concatenates the phases explicitly. A generic operational semantics
and loop-refinement proof for arbitrary input graphs is not formalized.

## Verification honestly recorded

Completed in this work:

- Mathematical proof and draft-source review.
- `1,936` exact weighted DP cases.
- `956` direction/precedence-convention greedy cases.
- Examples with `n=5,10,25,100` give greedy value `4` and optimum `n+2`.
- Static Challenge/Solution statement and proof-placeholder checks.

**Not run:** Lean compilation, `#print axioms`, Comparator, or NanoDa. No kernel
verification or Palomar acceptance is claimed. The implementation and Solution
have proof bodies; only the Challenge has intentional placeholders.

```sh
python checks/verify.py
python checks/verify.py --example 10
python checks/check_package.py
```

For later compiler verification, using the pinned toolchain:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/TraceCut/comparator.json
```

Palomar project path:
`kececioglu1993.5-greedy-trace-obstruction/lean`.
The package is prepared for submission review; it has not been submitted.

## Source audit and priority

This 1993 target was selected after checking the older metric sum-of-pairs
hardness questions. A hardness theorem for **weighted** SP alignment would not
resolve the unweighted questions, so that route was parked. The present result
addresses the source's named heuristic directly and works for an infinite family.

Primary sources:

- [Kececioglu 1993](https://doi.org/10.1007/BFb0029800), especially pp. 108,
  112–116 and 118. [Author PDF](https://www2.cs.arizona.edu/~kece/Research/papers/K93a.pdf).
- [Janosch Fauster's thesis](https://www.ac.tuwien.ac.at/files/pub/fauster_03.pdf),
  §4.1, p. 36. Despite the filename, its title page is dated 24 February 2004.

The root question, other source policies and novelty review remain open.
Apache-2.0; research directed by The-Anh Vu-Le and prepared with OpenAI Codex
(GPT-6 Astra Pro).
