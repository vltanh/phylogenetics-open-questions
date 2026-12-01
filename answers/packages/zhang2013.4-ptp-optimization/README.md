# Exact optimization of the original PTP model

**Question:** [`zhang2013.4`](https://github.com/vltanh/phylogenetics-open-questions/blob/f1b72f26a0a0763302ac7caf90e0f060fc6fd719/questions.tsv), theoretical phylogenetic metagenomics.
**Status:** substantial partial resolution. The original two-rate PTP optimization
problem has an exact algorithm for arbitrary finite rooted binary trees with
positive branch lengths. Multi-rate PTP and GMYC remain open here.

The [draft paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex) give the proof.
The [exact Python solver](checks/ptp_exact.py) reads Newick and reconstructs the
optimal species partition. The [Lean proofs](lean/PTPExtrema/Main.lean)
contains proof terms for the paper's mathematical claims.

## Result

For each number of speciation branches, keep only the minimum and maximum
attainable total speciation length. At fixed rates and count, the actual PTP
log likelihood changes by

`(coalescent rate − speciation rate) × (new length − old length)`.

One endpoint therefore dominates every discarded cut at the **same rates**.
This preserves joint optimization over rates, count-only penalties, and species
count constraints. Ordered rates need only the largest length at each count.
A bottom-up convolution constructs the endpoints with an exact quadratic budget:
for `m` internal vertices, the dense child count-pair budget is `m(m+1)/2`.
Each pair supplies at most four endpoint combinations and constant-time extrema
updates. Every retained summary has an actual stop/split cut witness.

The extrema construction takes **O(n²) arithmetic operations** and **O(n²) states**
including reconstruction pointers for `n` leaves. Rational branch lengths allow
exact profile comparisons after dropping the common `exp(-number of edges)`
factor. This is a polynomial-bit algorithm; the quadratic bound is not a bound
on big-integer bit complexity.

“Two-rate PTP” here means one global speciation rate and one global coalescent
rate, called **single-rate PTP** in mPTP software. The algorithm optimizes the
fixed input tree; it does not certify biological species boundaries.

## Why this target

The question dates to Zhang et al. (2013),
[doi:10.1093/bioinformatics/btt499](https://doi.org/10.1093/bioinformatics/btt499).
Kapli et al. (2017), §2.1,
[doi:10.1093/bioinformatics/btx025](https://doi.org/10.1093/bioinformatics/btx025),
explicitly leave polynomial-time original PTP optimization open and describe a
greedy DP. Their later algorithm is important prior work, not a new result of
this directory. The contribution here is an exact endpoint characterization and
algorithm for the original objective. Novelty remains subject to broader
literature and human review.

## Run

Only Python's standard library is required.

```sh
python3 checks/ptp_exact.py checks/example.nwk
python3 checks/ptp_exact.py checks/example.nwk --ordered
python3 checks/ptp_exact.py checks/example.nwk --species 4
python3 checks/verify.py
python3 lean/scripts/check_package.py
```

Input is rooted binary Newick with unique leaf labels and strictly positive
branch lengths. Optional internal labels, quoted labels, bracket comments and
decimal/scientific branch lengths are supported. A root stem length is ignored.
Zero or missing branch lengths are rejected. A nonempty process of zero total
length has an unbounded fitted rate, not a finite `0/0` score.

The solver returns an exact rational likelihood factor and the species
partition. For arbitrary additional rate constraints, the endpoint theorem
remains valid, but evaluating the constrained rate optimum needs its own method.
The CLI handles unconstrained positive rates and ordered rates only.

## Checked results

`checks/verify.py` independently enumerates cuts for **3,941** rooted ordered
binary trees with at most five leaves and all assignments of lengths in `{1,3}`.
It checks every countwise endpoint, global and count-constrained optima for both
rate variants, and the exact quadratic work identity. The committed
[check results](checks/results.json) record that run.

The six-leaf witness in `checks/example.nwk` has 10 edges and total length 41.
The exact solution has 6 speciation edges of total length 11. The one-state
local-score recurrence described in Kapli et al., §2.1, chooses 8 edges of length
19. The exact/greedy profile ratio is
`152852067369 / 149923840000 > 1`.
This is a mathematical recurrence comparison for unconstrained rates, not a
benchmark of the upstream executable's rounding, branch cutoff or LRT behavior.

## Lean and Palomar

The pinned Lean build and local axiom audits passed for all 21 targets. An independent agent also checked the actual-cut bridge, extrema proofs,
rate-fitting inequalities and pinned Mathlib API signatures without finding a
concrete flaw. The proof library and Solution contain no `sorry`, `admit`, custom axioms or unsafe code.
The twenty-one intentional Challenge placeholders are independent proof tasks.
All twenty-one theorem signatures match the library and Solution exactly; the
Challenge's shared definitions match `Defs.lean` byte for byte.

The formal development includes actual tree cuts, both directions of the
cut/summary correspondence, endpoint preservation, same-rate domination,
upper-bound equivalence, count and state bounds, streaming compression,
quadratic count-pair work, exponential MLE, and ordered-rate pooled fitting.
The Python program, rational witness and operational complexity interpretation
are not compiled-program refinements in Lean. The manuscript's alignment table
states this boundary.

The Palomar submission directory is `lean/palomar/PTPExtrema/`; its metadata,
Challenge, Solution, Comparator config, pinned manifest and audit are present.
The project path is `drafts/zhang2013.4-ptp-optimization/lean`. Lean and Mathlib are pinned
to `v4.37.0-rc1` (Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`).

Reproduce the pinned build and local axiom audit:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
```

Comparator and NanoDa validation are pending. Run the separate source checks from this directory:

```sh
python3 lean/scripts/check_package.py
```

Rebuild the paper using `tectonic docs/paper.tex` or `latexmk -pdf` in `docs/`.

## Remaining work

Multi-rate PTP attaches separate fitted coalescent scores to species subtrees;
these depend on more than count and total speciation length. A two-extrema table
therefore does not solve that model. Exact multi-rate complexity, GMYC, empirical
benchmarks, human review, Lean compilation and Comparator checking remain open.
The full catalogue row should not be marked solved on the strength of this result.

## Credits and license

The-Anh Vu-Le directed the work. OpenAI Codex developed the proof, implementation,
manuscript and Lean draft. A separate Codex agent audited the original model and
found the greedy-pruning witness. No human has checked the proof line by line.
Apache-2.0, as in the repository [LICENSE](../../../LICENSE).
