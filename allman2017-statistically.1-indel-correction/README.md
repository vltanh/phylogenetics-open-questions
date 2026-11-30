# Hidden-ancestor indel parameters from overlapping count contrasts

Question **`allman2017-statistically.1`**, from [Allman, Rhodes and Sullivant
(2017)](https://doi.org/10.1089/cmb.2015.0216): derive rigorous model-based k-mer
corrections under an explicit insertion/deletion process.

**Main result: all nine branch parameters of a three-leaf star are identifiable
from leaf-only population count and length moments.** The common ancestral
sequence is hidden and uniform; its length is prescribed. Each independent
terminal channel has Bernoulli survival, at most one fresh uniform insertion
per ancestral position, and symmetric substitution. Survival and substitution
correlations are positive, and insertion probabilities are less than one.

The result follows from exact finite two-leaf moment formulas that retain all
shared deletion gaps. For two leaves, we characterize every possible indel
labeling and its substitution-correlation product; an explicit ambiguity shows
why a pair alone can be insufficient. Three leaves remove that ambiguity.
The earlier observed-ancestor inverse remains as a supporting theorem.

Read [the paper](docs/paper.pdf), [LaTeX source](docs/paper.tex), and
[verification record](docs/VERIFICATION.md). The package contains a source-reviewed
Lean proof draft and **39 independent Palomar targets**. **Lean has not been
compiled.** Kernel checks, Comparator, NanoDa, human review, and submission remain
pending. This is a partial answer for a restricted channel and tree shape.

## Exact hidden-ancestor formulas

For signs, let `F_k(S)` sum the products in all overlapping k-mers. It is a fixed
linear contrast of the observed k-mer count vector. Uniform DNA can be projected
by `A,C → +1`, `G,T → −1` under the four-state symmetric model.

For two branches with survival `p_j`, insertion probability `u_j`, and
substitution correlation `ρ_j`, define:

```text
A = p₁ p₂ ρ₁ ρ₂
H = (1 − u₁)(1 − u₂)
K = (1 − p₁)(1 − p₂)
d = H K
D_m(d) = sum over 0 ≤ i < j < m of d^(j − i − 1)

E[F₁(Y₁) F₁(Y₂)] = m A
E[F₂(Y₁) F₂(Y₂)] = A² H D_m(d)
E[length(Y_j)] = m (p_j + u_j)
Var[length(Y_j)] = m [p_j(1 − p_j) + u_j(1 − u_j)]
```

A pair of common surviving originals becomes consecutive in both outputs when
both branches delete every intervening original and suppress every intervening
insertion. Each skipped site contributes `d`. Such created adjacencies survive
the expectation and must be counted. The finite proof integrates independent
inserted letters and unmatched ancestral signs to zero, then averages the actual
adjacency indicators.

## What two leaves and three leaves identify

The normalized length mean `s_j` and variance `v_j` give
`t_j = (s_j² − s_j + v_j)/2 = p_j u_j`. The roots of
`z² − s_j z + t_j` are the unordered pair `{p_j,u_j}`. Therefore
`d = (1 − s₁ + t₁)(1 − s₂ + t₂)` is known before choosing labels.
The first cross moment identifies `A`; the second identifies `H`, since
`D_m(d) > 0` for known `m ≥ 2`.

The full two-leaf ambiguity consists of at most four **indel labelings**:
choose which root is survival on each branch, retain those with the correct
`H`, and require `0 < A/(p₁p₂) ≤ 1`. That quotient is the substitution-correlation
product for the retained labeling. The individual branch correlations generally
remain unidentifiable; the full six-parameter set is not a four-point fiber.
Boundary and repeated-root cases are covered.

If both insertion probabilities are less than one, a genuinely different
labeling must swap both branches and satisfy `H = K`. For example the branch
triples `(p,ρ,u)`

```text
(4/5, 1, 3/5) ; (1/5, 1, 3/5)
(3/5, 1, 4/5) ; (3/5, 4/9, 1/5)
```

have the same selected moments at every ancestral length but substitution
products `1` and `4/9`. Equality of complete sequence distributions is not claimed.

For three leaves, each pair gives `H_ij = h_i h_j`, where `h_j = 1 − u_j > 0`.
The three positive factors are unique: `h₁² = H₁₂ H₁₃/H₂₃`, then the other
factors follow by division. This recovers all insertions and survivals. The
three recovered products `ρ_i ρ_j` then recover all three positive correlations
by the same argument. This is the main formal theorem
`three_leaf_star_identifiable`.

## Observation regime and limits

These are population moments over independent random ancestors and channels.
Independent replicated loci must share the prescribed ancestral length and
branch parameters. No ancestral letters or ancestral k-mer counts are observed
for the main result. The proof does not establish recovery of an unknown
ancestral length, single-sequence consistency, a general-tree additive metric,
TKF91, or closure of this terminal Bernoulli channel under edge composition.

The formal output is represented by ordered active slots. Count identities
connect those slots with actual overlapping windows. A separate emitted Lean
`List`/`String` refinement is not included; exact executable checks independently
construct literal strings and count their overlapping words.

For an **observed** uniform random ancestor, the supporting inverse is
`a = pρ`, `b = (pρ)²(1−u)`, `r = p+u`, so
`u = 1−b/a²`, `p = r−1+b/a²`, `ρ = a/p`. Its complete image is
`a>0`, `0≤b≤a²`, `a≤r−1+b/a²≤1`, including insertion probability one.

## Prior work

[Daskalakis and Roch (2013)](https://doi.org/10.1214/12-AAP852) already use
centered block correlations for indel reconstruction. First-order correlation
and Walsh cancellation are established. [Hera et al. (2025)](https://doi.org/10.4230/LIPIcs.WABI.2025.16)
and [their 2026 journal article](https://doi.org/10.1186/s13015-026-00299-9)
already give mutation-rate estimators for a different geometric insertion
channel with known input sequences and different theoretical observables.
[Xue, Legried and Fan (2024)](https://arxiv.org/abs/2410.09620) already prove
joint root/tree/rate identifiability under binary TKF91 using length and one-mer
moments. Their fixed ancestor and continuous-time channel differ from this model.
The candidate addition here is the exact two-leaf shared-gap correction,
complete label ambiguity, and hidden-ancestor three-leaf identification.
Targeted searches found no duplicate of this scoped result; exhaustive novelty
review remains pending. [Fan, Legried and Roch (2022)](https://doi.org/10.1214/22-AAP1805)
explain why fixed-k moment identification is distinct from single-sequence
consistency. See [the source audit](docs/source-audit.md).

## Reproduce and use

```sh
python3 checks/verify.py
python3 checks/verify_two_leaf.py
python3 lean/scripts/audit.py
```

The original checks pass 82 channel cases, 56,914 weighted emitted-string
outcomes, 33,825 slot/string identities, and 1,872 inverse triples. The extension
passes **66 two-leaf cases**, **169,752 conditional emitted-string records**,
**768 label cases**, and **nine three-leaf star inversions** from **74,556** further
conditional string records. Each star check recovers all nine branch parameters.
All enumeration and inverse comparisons use exact rational arithmetic.

```sh
python3 checks/estimate_two_leaf.py --ancestor-length 200 leaf_pairs.tsv
python3 checks/estimate_two_leaf.py --moments population.json
python3 checks/estimate.py observed_ancestor_pairs.tsv
```

The leaf-only TSV uses `leaf1` and `leaf2` columns. The population JSON interface
is documented in the script. Finite samples need not satisfy the population
moment equations; the prototype reports all physically feasible root labelings
ranked by second-moment residual, rather than assigning a confidence claim.
The older observed-ancestor prototype uses `ancestor` and `descendant` columns.
Neither prototype has an accuracy or efficiency theorem.

For future kernel verification, the project pins Lean and Mathlib
`v4.37.0-rc1`:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/IndelMoments/comparator.json
```

These Lean commands have not been run. The independent Challenge imports only
Mathlib and contains copied definitions. Solution wrappers import the proof
library through `Main.lean`; all target signatures match exactly. The source
archive is [submission/indel-moments-palomar.zip](submission/indel-moments-palomar.zip),
with checksum in `submission/SHA256SUMS`. Palomar project path:
`allman2017-statistically.1-indel-correction/lean`.

## Layout

| Path | Contents |
| --- | --- |
| `docs/` | Paper, source audit, verification boundary |
| `lean/IndelMoments/Defs.lean` | Explicit product laws and observable count moments |
| `Fourier.lean`, `Channel.lean` | Count identities, finite orthogonality, original channel |
| `TwoLeaf.lean` | Hidden-ancestor window bridge, arbitrary deletion gaps, exact moments |
| `LengthVariance.lean` | Actual emitted-length mean/variance bridge |
| `LeafRecovery.lean` | Complete two-leaf label equivalence and collision |
| `StarRecovery.lean` | Identification of all nine star branch parameters |
| `Recovery.lean` | Supporting observed-ancestor inverse and feasible image |
| `lean/palomar/IndelMoments/` | Independent Challenge/Solution, v0.4 metadata |
| `checks/` | Exact literal-string enumeration and diagnostic prototypes |

The-Anh Vu-Le directed the work. OpenAI Codex developed the proposed mathematics,
manuscript, proof draft and checks. Agent source review is not Lean kernel
verification. Apache-2.0, following the repository license.
