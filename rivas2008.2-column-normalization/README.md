# Hidden-column marginalization and ordered normalization

This directory addresses `rivas2008.2` through a complete obstruction and correction for the likelihood formulas in [Rivas and Eddy (2008)](https://doi.org/10.1371/journal.pcbi.1000172). It follows the paper / Lean / independent Palomar layout of `fischer2025-perfect.3-fixing-taxon-extremum`.

**The main discrepancy is independent of alignment-ordering conventions.** On a deletion-only two-tip tree, take geometric root parameter `p = 1/2` and deletion probability `1/2` on each branch. After residue identities are summed out, the event consisting of exactly one homologous visible column has probability **4/49** under the stated generative model. Equation (29) gives **1/14**. The explicit letter-marginal proof covers the original F84 alphabet with arbitrary stochastic substitutions and normalized root composition. Six explicit ancestral histories, each with at most three root residues, already contribute `83/1024 > 1/14`.

The [paper](docs/paper.pdf) gives the complete proofs. The [Lean project](lean/ColumnNormalization/Main.lean) supplies complete proof drafts for every new numbered result. The source has been reviewed against pinned Mathlib APIs and checked independently with exact finite computations. **Lean was not compiled; kernel verification and Comparator execution remain pending.**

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

For every arbitrary nonnegative finite weight vector, `θ = 1/(1+T)` gives the proper generative column law `θ ∏(θw)`, with its exact normalized erasure marginal. This is a new choice of column law, not a claim that the original continuous-time sequence dynamics or branch conditionals are preserved.

## Scope and convention boundary

The deletion counterexample concerns one homologous visible column and survives a quotient that identifies orders of incomparable insertion columns. Its invisible root residues occupy different ordered ancestral positions and must all be marginalized.

The branching classification explicitly concerns **literal ordered alignments**. A canonical ordering or a homology quotient changes that sample space, so the classification must not be transferred to it without another argument.

The broader request for a genuine arbitrary-rate continuous-time evolutionary process and its full likelihood algorithm remains open here. The complete result is that an extension cannot retain the published hidden-column expression while preserving the original generative marginal even in the deletion-only submodel. No catalogue status file is changed.

## Verification and files

The independent exact checks use Python's standard-library `Fraction` arithmetic:

| Check | Coverage |
|---|---:|
| Actual ordered histories and gap-run inverse | 23,065 histories |
| Actual erasure fibres vs placement counts | 3,414 fibres |
| All chosen small-tree parameter assignments; independent active-edge path comparison | 7,401 cases |
| Actual finite-alphabet tree recursions | 184 models, 17,692 column patterns |
| Arbitrary-letter marginal and every-length pushforward | 34,192 labelled history words across four models |
| Concrete deletion witness | Six distinct histories; exact `83/1024` |

Run the noncompiling checks from this directory:

```sh
python3 checks/verify.py
python3 lean/scripts/package_sources.py
python3 checks/check_sources.py
python3 checks/package.py
```

The package has 76 independent target statements. Challenge and Solution import only Mathlib and copy the same concrete definitions and proof statements. Only Challenge contains intentional theorem holes. `definition_names` in Comparator is empty: there are no definition holes and no permitted definition-body changes. [COVERAGE.md](COVERAGE.md) maps the paper to formal declarations; [VERIFICATION.md](VERIFICATION.md) records what was and was not executed.

Lean is pinned to `v4.37.0-rc1`; Mathlib is pinned by the manifest to commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. A later authorized compiler run should build the project, run the provided axiom audit, and run the official Comparator using the supplied configuration. Those steps are not asserted to have run.

The [submission archive](submission.zip) includes the paper, complete source, independent Challenge/Solution, Comparator configuration, v0.4 metadata, pinned dependencies, exact checks and source review records. It is prepared for submission, but no external Palomar submission is claimed.

## Research record

[RESEARCH_NOTE.md](RESEARCH_NOTE.md) records the source equations, novelty audit, alignment-convention distinction, corrected arithmetic, and the genuine sequence-process route that was considered but not claimed as solved. Fresh all-state GitHub search found no previous `rivas2008` pull request before this work.

The-Anh Vu-Le directed the work. OpenAI Codex developed the mathematics, wrote the draft and formal source, and performed the recorded agent reviews. The original authors have not been contacted, and no human endorsement is claimed. Code is Apache-2.0, following the repository licence.
