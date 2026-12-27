# Hidden-column marginalization and ordered normalization

This directory addresses `rivas2008.2` through a complete obstruction and correction for the likelihood formulas in [Rivas and Eddy (2008)](https://doi.org/10.1371/journal.pcbi.1000172).

**The main discrepancy is independent of alignment-ordering conventions.** On a deletion-only two-tip tree, take geometric root parameter `p = 1/2` and deletion probability `1/2` on each branch. After residue identities are summed out, the event consisting of exactly one homologous visible column has probability **4/49** under the stated generative model. Equation (29) gives **1/14**. The explicit letter-marginal proof covers the original F84 alphabet with arbitrary stochastic substitutions and normalized root composition. Six explicit ancestral histories, each with at most three root residues, already contribute `83/1024 > 1/14`.

The [paper](docs/paper.pdf) presents the results. The [Lean project](lean/ColumnNormalization/Main.lean) proves the ordered-word normalization theorem, the actual erasure-fibre formula, the deletion-only discrepancy and the pure-insertion classification.

## Results

For a finite column alphabet with nonnegative weights `w`, write `T = Σ w`. The ordered-word weight `C ∏ w` is normalized exactly when `T < 1` and `C = 1 − T`; if `T ≥ 1` and `C > 0`, its mass series diverges.

If an invisible all-gap column has weight `g`, erasing it from a complete column word gives

\[
 P(y_1\cdots y_L)=\frac{C}{(1-g)^{L+1}}\prod_{j=1}^Lw(y_j).
\]

The exponent `L+1` counts the possible hidden runs before, between, and after the visible columns. A single denominator is correct at all lengths exactly when invisible mass is zero or every visible weight is zero. The Lean proof uses the actual erasure fibre and proves its gap-run bijection.

For the source's pure-insertion tree recursion, define

\[
 D_t=(1-\xi_e)D_l(1-\xi_f)D_r,\qquad
 F_t=\xi_eD_l+F_l+\xi_fD_r+F_r.
\]

The actual column mass is `S = pD + F`, and the extra termination factor is `C = (1−p)D`. The complete ordered-alignment classification is:

| Insertion activity | Literal ordered-alignment mass |
|---|---|
| All positive insertion parameters lie on one root-to-leaf lineage | Exactly 1 |
| Activity branches, and `S < 1` | `1 + (D+F−1)/(1−S) > 1` |
| `S ≥ 1` | Divergent |

This holds for arbitrary finite residue alphabets, stochastic substitution kernels, and insertion-letter distributions. The scalar recursions test the condition without enumerating leaf-column patterns. A two-tip example with `p=1/2` and both insertion parameters `1/4` has ordered mass `9/7`; setting both insertion parameters to `1/2` makes the mass series diverge.

For every finite nonnegative weight vector, `θ = 1/(1+T)` gives the proper generative column law `θ ∏(θw)`, with its exact normalized erasure marginal. This construction specifies a law on finite ordered columns.

## Scope and convention boundary

The deletion counterexample concerns one homologous visible column and survives a quotient that identifies orders of incomparable insertion columns. Its invisible root residues occupy different ordered ancestral positions and must all be marginalized.

The branching classification explicitly concerns **literal ordered alignments**. A canonical ordering or a homology quotient changes that sample space, so the classification must not be transferred to it without another argument.

The broader request for a genuine arbitrary-rate continuous-time evolutionary process and its full likelihood algorithm remains open here. The complete result is that an extension cannot retain the published hidden-column expression while preserving the original generative marginal even in the deletion-only submodel.

## Verification and files

The exact checks use rational arithmetic to evaluate ordered root histories and erasure fibres, to sum finite-alphabet column probabilities and to compare the branching criterion with active-edge paths.

```sh
python3 checks/verify.py
python3 checks/check_sources.py
cd lean
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/ColumnNormalization/comparator.json
```

[COVERAGE.md](COVERAGE.md) maps the paper's results to the formal declarations. [VERIFICATION.md](VERIFICATION.md) gives the verification scope and reproduction commands.
