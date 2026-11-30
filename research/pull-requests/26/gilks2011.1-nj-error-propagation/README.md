# gilks2011.1 — Sharp error bounds for standard NJ reductions

**Partial result.** For standard equal-weight neighbor joining, arbitrary merge
histories have a sharp input-error amplification bound of two. For a history
fixed independently of the noise, we give exact coefficient energies, a sharp
three-quarters variance bound, a necessary-and-sufficient stepwise dissipation
criterion, and a sharp covariance-cap threshold of **1/13**.

The broader catalogue question remains open: these statistical formulas do not
account for conditioning on a history selected from the same noisy distances.

## Question and prior work

- Catalogue ID: `gilks2011.1`, gene-tree estimation / distance-based inference.
- Source: Gilks, Nye, and Liò, *A Variance-Components Model for Distance-Matrix
  Phylogenetic Reconstruction* (2011), Section 2.1, p. 4,
  [DOI](https://doi.org/10.2202/1544-6115.1574),
  [full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC3535883/).
- The source asks when recursive distance imprecision accumulates or dissipates.
- The profile–correction identity used here is **prior work** in Price, Dehal,
  and Arkin, *FastTree* (2009), “Distances between Internal Nodes”,
  [DOI](https://doi.org/10.1093/molbev/msp077),
  [full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC2693737/).
- Gilks et al. already establish a structured covariance representation and
  efficient propagation for their GLS procedure (Section 2.8, Eq. 43). We do
  not claim that architecture or the general idea of covariance propagation.

The proposed contribution is the sharp coefficient bounds, threshold, and
shape characterization for the standard NJ recurrence. Targeted primary-source
search did not find these exact statements; historical priority requires review.

## Results

Let `q(C)` be the sum of squares of the balanced leaf-profile weights. Set
`q(leaf)=1`, `v(leaf)=0`; merging `A,B` gives

```text
q(C) = (q(A)+q(B))/4
v(C) = q(A)q(B)/4
```

For the distance between active clusters `C,D`, the exact coefficient norms are

\[
L=1+\tfrac12 1_{C\text{ composite}}+\tfrac12 1_{D\text{ composite}},\qquad
V=q(C)q(D)+v(C)+v(D).
\]

| Result | Scope |
|---|---|
| `L ≤ 2`, sharp | Every history, including the history selected adaptively, when the reference uses that same history |
| `V ≤ 3/4` after either endpoint has been merged | Fixed history; uncorrelated input pair errors of common variance one |
| Variance can rise from `5/16` to `3/8` in one merge | Exact six-taxon example; local monotonicity fails |
| Balanced clusters dissipate; combs retain a `5/12` variance floor against a singleton | Arbitrarily large merge shapes |
| Variance envelope `(3+13ρ)/4` is sharp | Marginal variance at most one; absolute off-diagonal covariance at most `ρ` |
| All affected entries are guaranteed variance at most one exactly when `ρ ≤ 1/13` | Uniform worst-case guarantee over the stated covariance class and fixed histories |

The covariance extremizer is the positive semidefinite matrix
`(1−ρ)I + ρssᵀ`, with `s=(1,1,1,1,−1,−1)`, on the six original distances
between the four leaves of two cherries. It is a valid abstract covariance
model; no claim is made that every sequence-evolution model can realize it.

## Files and checks

- `docs/paper.tex`, `docs/paper.pdf`: complete draft, proofs, literature boundary, and paper/Lean mapping.
- `lean/NJError/Defs.lean`, `lean/NJError/Main.lean`: reviewed **uncompiled** proof drafts.
- `monitor.py`: exact-rational sidecar with constant arithmetic-operation cost
  per merge/query and linear auxiliary storage.
- `checks/verify.py`: independent symbolic execution of actual NJ reductions on
  original unordered-pair basis vectors.
- `lean/palomar/NJError/`: independent Challenge, Solution, Comparator config,
  and v0.4 metadata (`formalization.yaml` uses JSON syntax, which is valid YAML).
- `lean/scripts/Audit.lean`: future elaborated-axiom audit commands.

Run the supplementary checks from this directory:

```sh
python checks/verify.py
python monitor.py
python lean/scripts/check_package.py
```

Exact checks passed for **6,822 active forests**, **26,458 pair forms**,
**48,921 covariances**, and **10,867 reduction transitions** through seven taxa.
Family formulas and the extremal covariance are also checked with rational
arithmetic. These checks do not establish the universal statements by enumeration.

The package has **29 exact Challenge/Solution statement pairs**. The library
and Solution contain no proof admissions or problem-specific axioms. Challenge
holes are deliberate. Definitions and signatures match statically. The manifest
pins Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` and
Lean `v4.37.0-rc1`.

**No Lean compilation, kernel verification, Comparator run, NanoDa run, or
Palomar submission has been performed.** The package is prepared for those
steps. Source review is not mechanical verification.

The exact repository/project coordinates and commands are in
[SUBMISSION.md](lean/palomar/NJError/SUBMISSION.md).

## Exact formalization boundary

Lean proves the standard NJ reduction identity, linearity, and an explicit
labelled-term expansion whose coefficient list is the same list used for the
norm and quadratic-form bounds. The scalar statistics are derived from those
coefficients; they are not assumptions replacing the NJ recurrence.

The formal model treats the three blocks as distinct original-pair coordinates,
as they are for disjoint active clusters. A full forest data structure, NJ
pair-selection loop, and measure-theoretic conditional estimator are not
formalized. The paper's probabilistic interpretation uses the finite covariance
quadratic form. All statistical claims require the stated fixed-history
condition. The deterministic bound excludes new rounding errors introduced
during the calculation and does not guarantee a correct topology.

## Remaining work

Selected-history inference, topology-error propagation, the original authors'
GLS procedure, other weighted reductions, and realistic correlated-noise classes
remain open. An observed NJ trace can be fed to the monitor, but doing so does
not turn its fixed-history formulas into valid post-selection confidence
intervals.
