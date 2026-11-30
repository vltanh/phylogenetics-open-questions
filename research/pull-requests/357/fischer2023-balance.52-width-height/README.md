# Exact width–height tradeoffs for rooted trees

**Status: Claimed.** This package addresses question **fischer2023-balance.52**, “Maximum width over maximum depth,” in the Tree shape and balance category. The mathematical scope is complete for the three requested tasks: recursiveness, the maximum and all maximizers among arbitrary rooted trees, and the maximum and all maximizers among binary trees for every leaf count.

The Lean draft has complete proof terms, has been reviewed at source level by two agents, and contains no admissions outside the intentional Challenge targets. **Lean compilation, kernel axiom inspection, Comparator and NanoDa execution have not been performed.** The package is prepared for those checks and Palomar submission; it has not been submitted externally or independently reviewed by a person.

## Main result

For a full rooted binary tree, let `n` be its leaf count, `h` its height, and `2j` its width at depth `k+1`. Write `wt` for binary popcount. For `j>0` and `k<h`, such a tree exists **if and only if**

\[
j\le2^k,\qquad
2j+\operatorname{wt}(2^k-j)+h-k-1\le n
\le 2^k+(2^{h-k}-1)j.
\]

Every integral leaf count between these bounds is realized by an actual tree. This gives a constructive description of the joint leaf-count, height and level-width feasibility region, beyond the original ratio question.

For `n≥2`, put `H=ceil(log₂ n)` and `k=H−1`. Define

\[
G(0,b)=0,\quad
G(i+1,b)=\begin{cases}
2^i+G(i,b-(2^{i+1}-1)),&2^{i+1}-1\le b,\\
G(i,b),&\text{otherwise}.
\end{cases}
\]

Then `J=1+G(k,n−k−2)`, `M=2J`, and the maximum ratio is **`M/H`**. A tree attains the maximum exactly when its height is `H` and either its final or penultimate level has `M` vertices. The penultimate possibility requires `M=2^(H−1)`. A maximum always exists with the widest level at depth `H`.

For arbitrary rooted trees without unary vertices, the maximum ratio is **`n`**, attained only by the star. The ratio admits a symmetric two-coordinate recursion carrying the ratio and a natural-number code of the full level profile. The code has unbounded bit length. No binary rule using only each child’s leaf count, height and maximum width can recover the parent’s ratio.

## Prior work and novelty boundary

The earlier repository package [fischer2023-balance.48-maximum-width](https://github.com/vltanh/phylogenetics-open-questions/tree/0960bcc7ac47dc7e28b8be676aaefecac5665507/fischer2023-balance.48-maximum-width) already solves unconstrained maximum width. Its minimum-frontier theorem, binary-digit inversion, profile coding, and width-alignment counterexample are credited inputs, not new claims here. Their required Lean modules are vendored unchanged with SHA-256 provenance.

The new ingredient is exact-height realization with both lower and upper leaf budgets, including every intermediate count. It proves the simultaneous attainment needed for the ratio and yields all maximizing shapes. The prior-work search found no earlier repository attempt or published resolution of question .52. This bounded search does not establish historical priority. See [docs/RESEARCH.md](docs/RESEARCH.md) and [docs/CREDITS.md](docs/CREDITS.md).

## Contents

- [docs/paper.pdf](docs/paper.pdf) and [docs/paper.tex](docs/paper.tex): five-page manuscript, with every numbered mathematical result mapped to Lean.
- `lean/WidthHeight/`: new actual-tree proof development.
- `lean/MaximumWidth/`: unchanged required imports from the credited .48 development.
- `lean/palomar/WidthHeight/`: independent Challenge, completed Solution, strict Comparator configuration, and formalization metadata.
- `lean/scripts/`: statement synchronization and axiom-audit scripts.
- `checks/solver.py`: exact ratio solver, fixed-height optimizer, and explicit witness constructor.
- `checks/independent_profiles.py`: independently written exhaustive level-profile check.
- `checks/results.json`: recorded numerical verification.
- [SUBMISSION.md](SUBMISSION.md), `submission.zip`, and `submission.sha256`: submission handoff and reproducible archive.

## Reproduce computations

```sh
python3 checks/solver.py 12 --newick
python3 checks/verify.py
python3 lean/scripts/sync_challenge_defs.py --check
python3 checks/static_audit.py
```

The completed checks cover **38,321** binary level profiles through 20 leaves, **19,000** feasibility cells, **3,372** actual witness constructions, **140** fixed-height optima, and **1,999** greedy outputs compared against an independent monotone search. A 100,000-leaf constructed witness has height 17 and maximum width 99,992. These finite checks supplement the uniform proof; they are not its justification.

Computing the ratio uses `H−1` greedy decisions. Constructing an explicit `n`-leaf witness uses `O(n)` vertex operations. Fixed-height optimization uses `O(h log n)` budget evaluations. These operation counts and the Python implementation are not certified by the Lean draft.

## Formal verification handoff

The project pins Lean `v4.37.0-rc1` and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The [submission instructions](SUBMISSION.md) give future build, axiom-audit and Comparator commands. No passing Lean log is supplied or implied.
