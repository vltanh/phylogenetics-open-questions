# The exact reach of homogeneous binary edge subdivision

This directory gives an exact stochastic interpretation of catalogue question
**`eriksson2004.6`**: which binary Markov edge families can be approximated by
subdividing edges and using one common stochastic transition matrix?

The answer is a complete characterization, with constructive approximations
and a sharp scope distinction between observed original vertices and hidden
branching vertices. The [paper](docs/paper.pdf) has seven pages; its
[LaTeX source](docs/paper.tex), [Lean proof draft](lean/SubdivisionClosure/Main.lean),
and [Palomar package](submission/README.md) are included.

**Status: independently source-reviewed, uncompiled Lean draft.** No successful
elaboration, kernel verification, executed axiom audit, Comparator, NanoDa,
Palomar submission, or acceptance is claimed.

## Exact characterization

Write

\[
K_p(t)=\begin{pmatrix}1-p+pt&p(1-t)\\(1-p)(1-t)&p+(1-p)t\end{pmatrix}.
\]

Here `(1−p,p)` is a stationary law and `t` is the determinant. A parameter pair
is admissible when `0 ≤ p ≤ 1`, `−1 ≤ t ≤ 1`, `p(1−t) ≤ 1`, and
`(1−p)(1−t) ≤ 1`. Every binary stochastic matrix has such a representation,
and `Kₚ(s)Kₚ(t) = Kₚ(st)`.

A family `(Mₑ)` is uniformly approximable by positive integer powers `Aᵐᵉ`
of one common stochastic matrix if and only if it has a common representation
`Mₑ = Kₚ(tₑ)` and belongs to at least one of these classes:

| Class | Exact condition |
| --- | --- |
| Nonnegative determinants | Every `tₑ ∈ [0,1]` |
| Symmetric stationary law | `p = 1/2`, with every `tₑ ∈ [−1,1]` |
| Discrete negative base | One admissible `λ ∈ (−1,0)` such that every `tₑ` is zero or a positive integer power of `λ` |

The theorem holds for **arbitrary index sets** under uniform coordinate
approximation. For finite edge families it characterizes their Euclidean
closure. It includes identity matrices, singular matrices, deterministic
boundaries, and negative eigenvalues.

The proof extracts a convergent subsequence of the shared base's two parameters.
A nonzero limiting power of a base with modulus below one must have a bounded
exponent, hence be an exact power of the limit. A limiting base eigenvalue of
`−1` forces `p = 1/2`. These facts exhaust the possible limits.

## Constructive and phylogenetic consequences

For nonnegative determinants, the matrices are approximable exactly when they
have a common stationary probability law. Successive powers of a positive
number `r` close to one form a geometric grid with mesh at most `1−r`.
In the symmetric case, even and odd powers of `−r` approximate positive and
negative targets. In the discrete case, nonzero targets retain their exact
exponents and zero targets use sufficiently large exponents. These are direct
finite constructions once a classification witness is supplied; no
polynomial-time real-input recognition algorithm is claimed.

On **every finite rooted tree**, summing the new subdivision vertices gives
the literal edge powers. With the root law fixed, the resulting full joint
distributions obey

\[
\operatorname{TV}(P_M,P_N)
\leq\sum_e\max_i\operatorname{TV}(M_e(i,\cdot),N_e(i,\cdot))
=\sum_e\max_{i,j}|(M_e)_{ij}-(N_e)_{ij}|.
\]

For a tree with `n` edges, coordinate accuracy `ε/(n+1)` therefore gives
joint-distribution error below `ε`. The same bound holds after any
marginalization, including retaining only leaves.

When **all original vertices are observed** and every parent state has
positive probability, the characterization is also necessary for joint-law
approximation. The proof recovers each edge kernel by conditioning and gives
the explicit stability bound

\[
\gamma |(M_e)_{ij}-(N_e)_{ij}|\leq4\operatorname{TV}(P_M,P_N)
\]

whenever the target parent-state probability is at least `γ > 0`.

### Commutation alone is insufficient

The positive stochastic matrices

\[
B=\begin{pmatrix}7/12&5/12\\5/6&1/6\end{pmatrix},\qquad
C=\begin{pmatrix}5/6&1/6\\1/3&2/3\end{pmatrix}
\]

commute and share stationary parameter `p = 1/3`, but cannot be approximated
simultaneously. Their determinants are `−1/4` and `1/2`. Any admissible
negative common base at this `p` has modulus at most `1/2`, so its positive
power values are at most `1/4`. This excludes the second determinant.

On the two-edge rooted star with uniform root law, this pair gives a strictly
positive three-vertex joint distribution outside the homogeneous subdivision
closure. The obstruction concerns its fully observed joint law.

## Scope and prior work

The original proposal appears in [Eriksson's ISSAC 2004 introduction](https://www.nickeriksson.com/pdf/phylogenetic-paper.pdf),
[DOI](https://doi.org/10.1145/1005285.1005308). That source leaves the mode of
approximation open and relaxes row sums for its algebraic invariant calculations.
This result explicitly uses stochastic matrices, hidden **new subdivision
vertices**, and a fixed original root law. It does not classify arbitrary real
unnormalized edge weights followed by global normalization.

The single-matrix positive-determinant embedding result is classical and is
credited to Kendall via [Baake–Sumner 2024, Theorem 2.4](https://doi.org/10.1007/s00285-024-02112-w).
The contribution here is the simultaneous discrete-power closure, including
the negative and parity cases, and its precise distribution consequence.

A refreshed audit covered 213 all-state pull requests and 228 remote heads;
no previous `eriksson2004.6` entry was found. The inspected literature yielded
no matching closure characterization. This documents the search, without
claiming exhaustive global priority. See the [research log](RESEARCH_LOG.md).

The complete leaf-only necessity problem, zero-parent-probability joint-law
boundary, and unrestricted algebraic version remain open in this work.
The rational membership procedure discussed in the research log is exploratory
and excluded from the paper's and formalization's claims.

## Paper and proof correspondence

| Paper | Main Lean declarations | Module |
| --- | --- | --- |
| Theorem 1.1: exact uniform closure | `subdivision_approx_iff`, `approximable_classified`, `classified_approximable` | `Closure`, `Grids` |
| Lemma 2.1: normal form, powers, stationary law | `stochastic_spectral`, `spectral_power`, `matrix_power`, `stationary_iff_spectral` | `Kernels` |
| Lemma 2.2: explicit geometric and parity grids | `geometric_grid`, `signed_grid`, `small_positive_power` | `Grids` |
| Lemma 2.3: bounded exponent and negative limit | `nonzero_power_limit`, `negative_power_limit` | `Limits` |
| Corollary 4.1: nonnegative sector | `nonnegative_approx_iff` | `Closure` |
| Proposition 4.2: positive commuting obstruction | `commuting_obstruction`, `positive_power_bound` | `Closure` |
| Lemma 5.1: literal hidden subdivision marginal | `pathSum_eq_power`, `subdividedMarginal_eq_joint` | `Kernels`, `Trees` |
| Theorem 5.2: tree and marginal error budgets | `joint_tv_le`, `marginal_tv_le`, `approximable_distribution` | `Trees` |
| Lemma 5.3: conditional recovery and stability | `pairMass_formula`, `conditional_entry_error` | `Observation` |
| Theorem 5.4: observed distribution characterization | `nondegenerate_iff`, `distribution_approx_iff` | `Observation` |
| Corollary 5.5: positive star distribution obstruction | `star_obstruction`, `star_nondegenerate` | `Observation` |

The independent Challenge imports only Mathlib and contains the exact shared
definitions. The Solution restates all **18 target headers** identically and
proves them from the substantive source. Proof files contain no admissions
or added axioms. The Challenge alone has 18 intentional placeholders. The
paper's full auxiliary-claim map is in Section 6.

## Verification and reproduction

The coordinating agent independently reviewed the mathematics, main Lean
sources, original model scope, and all seven PDF pages. Review is separate
from compilation; no human line-by-line review is claimed.

The exact rational checker passed **225 matrix-power/normal-form checks**,
**600 literal hidden-path sums**, **56 constructive approximation coordinates**,
**84 tree and leaf total-variation checks**, and **1,344 conditional-recovery
checks**. Its largest subdivision length was **670**. The saved report is
[`checks/results.json`](checks/results.json).

From this directory:

```sh
python3 checks/verify.py
python3 lean/scripts/sync_challenge_defs.py --check
python3 checks/check_package.py
python3 checks/package.py
python3 checks/check_package.py --archive
```

The mathematical checker uses the standard library. Package validation needs
`PyYAML` and `jsonschema`; the v0.4 schema is bundled for offline validation.
Rebuild the paper with `latexmk -pdf paper.tex` from `docs/`.

Formal gates **not executed**:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
```

After a successful build, run [leanprover/comparator](https://github.com/leanprover/comparator)
against `palomar/SubdivisionClosure/comparator.json` using its documented CLI.
Comparator is not an added Lake dependency. The configuration requests NanoDa
and permits only the standard axioms; this is a policy, not an executed audit.

Lean is pinned to `v4.37.0-rc1`, with Mathlib revision
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The reproducible archive and file
hash manifest are in `submission/`; the project path is
`eriksson2004.6-subdivision-closure/lean`.

## Credits and license

The-Anh Vu-Le directed the research. OpenAI ChatGPT/Codex agents using
GPT-6 Astra Pro developed and reviewed the mathematics, Lean draft, manuscript,
computations, and package. The layout follows
`fischer2025-perfect.3-fixing-taxon-extremum`, with independent status and
provenance metadata. Apache-2.0; see [LICENSE](LICENSE).
