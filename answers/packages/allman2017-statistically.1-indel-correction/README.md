# Hidden-root tree reconstruction from length and composition moments

**Status: Partial** for catalogue question **`allman2017-statistically.1`**.
**Claimed:** a complete population correction for the finite Bernoulli indel
channel stated below, including zero-variance internal edges. General indel
models and a useful finite-sample phylogenetic estimator remain open.

The question comes from [Allman, Rhodes and Sullivant (2017)](https://doi.org/10.1089/cmb.2015.0216).
Read the [paper](docs/paper.pdf), [source](docs/paper.tex),
[tree theorem](docs/tree-section.tex), and [verification record](docs/VERIFICATION.md).
The package contains an exact rational reconstruction program, literal-string
checks, compiled Lean proofs, and **178 independent Palomar targets**.
**All 178 targets pass the pinned build, complete 1233-declaration standard-axiom audit and actual con-ron/NanoDa/Lean checks.** [Current audit](docs/AUDIT.md).

## Main result and model

Each input symbol on edge `e` independently produces a fresh uniform insertion
with probability `u_e`, followed by a retained, symmetrically substituted input
symbol with probability `p_e`. The substitution sign has mean `ρ_e`.
Outputs are literal strings and channels compose along the tree.

The theorem allows any finite rooted tree with at least three leaves and no
unary internal vertices, with:

- `0 < p_e ≤ 1`, `0 < ρ_e ≤ 1`, and `0 ≤ u_e ≤ 1`.
- A hidden iid uniform root of unknown fixed integer length `m ≥ 1`.
- Independent edge draws conditional on parent strings.

There is **no positive internal-variance requirement**. Deterministic doubling,
no-indel internal edges, multifurcations and zero substitution lengths are allowed.
The observed inputs are population moments; independent replicated loci must
share the tree, root length and channel parameters.

The moments determine:

1. The **rooted indel quotient**, contracting internal edges with `p=1,u=0`,
   its retained survival/insertion parameters, and the unknown root length.
2. The **full original pure-substitution distance**, including substitution on
   the contracted internal edges.
3. The separate **reduced unrooted topology**, suppressing a degree-two root
   and contracting full-identity internal edges `(p,u,ρ)=(1,0,1)`, with corrected
   substitution correlations on every reduced edge.

If no internal edge has `p=1,u=0`, the rooted quotient is the original tree.
A root location inside a pure-substitution component, invisible identity
branching and the individual factors at a degree-two root are not identified.
The selected-moment root gauge does not assert equality of complete sequence laws.

## Explicit inverse

For each leaf define `L = length`, `S = N₊−N₋`, `Q = (S²−L)/2` and `T = L*S`.
**Q sums all unordered position pairs, not contiguous two-mers.** These are
functions of length and one-mer composition only.

Use `M_i = E[L_i]` and five moments per unordered pair:
`W_ij = E[L_i L_j]`, `C_ij = E[S_i S_j]`, `D_ij = E[Q_i Q_j]`,
`Z_ij = E[T_i S_j]`, and `Z_ji = E[S_i T_j]`.
For the original LCA `w`:

```text
r_ij = (W_ij − M_i*M_j)/(M_i*M_j) = Var(L_w)/M_w²
M_w  = 1/(1 + r_ij − 2*D_ij/C_ij²)
B_wi = Z_ij/C_ij − M_i*(1 + r_ij)
```

Order the pairs `(r_ij, M_w)` lexicographically. Along an edge, normalized
variance increases unless its offspring variance is zero. Zero variance means
`p=1` and `u∈{0,1}`: `u=1` doubles the mean, whereas `u=0` preserves both
coordinates. Thus labels increase exactly on edges with nontrivial indel action.
Thresholding these labels recovers the rooted indel quotient.

For a quotient edge `w→v` and any descendant leaf `i`, use `B_vi=0` if `v=i`:

```text
p_e = 1 − (B_wi − B_vi)*M_v/M_i
u_e = M_v/M_w − p_e
ρ_path(i,j) = C_ij / [M_LCA * product of quotient-path p_e]
d(i,j) = −log ρ_path(i,j)
```

A contracted edge has growth one, intercept zero and survival one. It therefore
changes neither the recovered indel coefficients nor the correction denominator.
The numerator is still the original-tree moment and preserves its substitution
signal. No independence of sign descendants at a contracted vertex is asserted.

The directly observed matrix

```text
A_ij = C_ij²/(M_i*M_j) = product of (p_e*ρ_e)²/(p_e+u_e)
```

provides a separate unrooted tree: every edge factor lies in `(0,1]`, equaling one
exactly for a full-identity edge. Classical additive phylogeny reconstructs its
reduced topology. Triple/quartet cross ratios then assign corrected substitution
correlations. The implementation uses rational multiplicative coordinates,
including exact rational limb square roots; logarithms are display values only.
This is a polynomial population inverse, not a statistical performance claim.

## Formal coverage and exact checks

The Lean source constructs actual finite distributions of emitted `List Bool`
strings and their full joint leaf law. Conditional regressions, internal iid
uniformity, path identities and observed fork moments are derived.
`TreeIndelQuotient.lean` proves zero-variance classification, pure-component
invariance, retained-edge inverses and preservation of the original metric.
`TreeLexTopologyObserved.lean` composes the actual joint law with quotient
hierarchy recovery. `TreeNormalizedMetric.lean` derives the separate normalized
path metric and its identity-edge boundary from original observations.

The hierarchy theorem takes a **structural** certificate connecting original
routes and pure tails to quotient clades. Moment identities and strict labels
are proved, not certificate assumptions. Automatic certificate construction,
global edge-witness selection, the classical additive-tree uniqueness theorem
and Python refinement are outside the formal sources. The paper and target map
record that boundary. All original formal targets are now compiled and kernel-checked; this modular boundary is retained.

The exact suite passes:

- **17 tree reconstructions**, including all-pure substitution trees, mixed
  components, deterministic internal doubling/chains and the all-zero metric.
- **19,908 weighted emitted strings**, 467 edge regressions and 94 pair moments.
- **164 recovered indel parameters**, 94 substitution paths and 77 substitution edges.
- Eight pure internal contractions, a full-identity contraction, a binary-root
  selected-moment gauge, and rejection of inconsistent products/intercepts.

The supporting suite also checks 66 two-leaf cases, 169,752 conditional string
records, 768 indel-label cases and nine known-length star inversions.

## Supporting overlapping-window results

For the contiguous overlapping contrast `F_k`, put
`A=p₁p₂ρ₁ρ₂`, `H=(1−u₁)(1−u₂)` and `d=H(1−p₁)(1−p₂)`. Then

```text
D_m(d) = sum over 0 ≤ i < j < m of d^(j−i−1)
E[F₁(Y₁) F₁(Y₂)] = m*A
E[F₂(Y₁) F₂(Y₂)] = A²*H*D_m(d)
```

Separated originals can become adjacent after shared deletions. The appendices
characterize every feasible two-leaf indel labeling, exhibit a substitution
product collision, and prove three leaves resolve it for prescribed `m≥2` and
`u_j<1`. Those restrictions apply to the supporting two-mer inverse only.

## Prior work and remaining scope

[Daskalakis–Roch (2013)](https://doi.org/10.1214/12-AAP852) already use centered
sign regressions and alignment-free reconstruction under indels.
[Ganesh–Zhang (2019)](https://arxiv.org/abs/1811.01121) allow asymmetric,
edge-specific indels under other restrictions.
[Xue–Legried–Fan](https://doi.org/10.1177/15578666261504447) already establish
joint ancestral/tree/rate identifiability. Their November 2026 journal article
is credited; its full text was unavailable, so the detailed comparison uses
[the accessible 2024 manuscript](https://arxiv.org/abs/2410.09620).
[Hera et al. (2026)](https://doi.org/10.1186/s13015-026-00299-9) study geometric
insertions using different observables. Classical tree-metric reconstruction
and cross-ratio inversion are also credited.

The proposed contribution is the combined degree-four ancestral-mean and
degree-three intercept inverse, with the lexicographic quotient that removes
the internal-variance restriction while preserving the original substitution
metric. General moment identifiability or heterogeneous-indel reconstruction
is not claimed as new. Targeted searches found no exact combined duplicate;
priority review remains incomplete. See [source audit](docs/source-audit.md).

Finite-sample inference, other insertion laws, nonuniform composition and
single-long-sequence consistency remain open here. Population identifiability
alone does not establish the latter ([Fan–Legried–Roch, 2022](https://doi.org/10.1214/22-AAP1805)).

## Reproduce and submit

```sh
python3 checks/verify_tree.py
python3 checks/tree_reconstruct.py checks/tree_example_moments.json
python3 checks/verify.py
python3 checks/verify_two_leaf.py
python3 lean/scripts/audit.py
python3 lean/scripts/build_submission.py
```

The program performs necessary compatibility checks; it does not claim a complete
feasibility characterization for arbitrary empirical moment arrays. A dedicated
zero-variance example is saved as `checks/tree_quotient_example_moments.json`
and `checks/tree_quotient_example_reconstruction.json`.

The prepared [submission archive](submission/indel-moments-palomar.zip) includes
the paper, pinned proof project, independent Mathlib-only Challenge, Solution,
Comparator configuration, official-v0.4 metadata and checksums. After extraction
the project path is `allman2017-statistically.1-indel-correction/lean`.
The **178 targets** and **142 copied definition commands** are source-audited.
Reproduce the completed machine verification:

```sh
cd lean
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=../checks/integration-evidence/comparator-both.json
```

No Palomar submission or acceptance is claimed. The-Anh Vu-Le directed the
project; OpenAI ChatGPT agents developed the proposed mathematics, manuscript,
proof drafts and checks. Apache-2.0, following the repository license.
