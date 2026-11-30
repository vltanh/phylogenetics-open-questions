# Hidden-root tree reconstruction from length and composition moments

Question **`allman2017-statistically.1`**, from [Allman, Rhodes and Sullivant
(2017)](https://doi.org/10.1089/cmb.2015.0216): rigorous alignment-free corrections
under explicit insertion/deletion models.

**Main result: an explicit population inverse on arbitrary rooted trees recovers
the topology, unknown ancestral length, every insertion and survival probability,
and a pure-substitution additive tree distance.** It uses only leaf lengths and
one-mer composition moments of degree at most four. The ancestor is hidden and
iid uniform. The finite edge channels have independent branch parameters.

Read the [paper](docs/paper.pdf), [LaTeX source](docs/paper.tex),
[new tree result](docs/tree-section.tex), and [verification record](docs/VERIFICATION.md).
The package includes a rational reconstruction program, exact literal-string
checks, source-reviewed Lean drafts, and **132 independent Palomar targets**.
**Lean compilation, kernel audits, Comparator, and NanoDa have not run.**
The proof modules are composed mathematically; their structural representation
boundary is documented below. No kernel-verified executable is claimed.

## Model and what is identified

Each input symbol on edge `e` produces an independent fresh uniform insertion
with probability `u_e`, followed by a retained, symmetrically substituted input
symbol with probability `p_e`. The substitution sign has mean `ρ_e`.
The outputs are literal strings, and the process is applied along every edge.
The composed channel need not belong to the same three-parameter family.

The theorem allows arbitrary finite trees with at least three leaves,
multifurcations, and no unary biological internal vertices. It requires:

- `0 < p_e ≤ 1`, `0 < ρ_e ≤ 1`, and **`0 ≤ u_e ≤ 1`**.
- Positive offspring variance `p_e(1−p_e)+u_e(1−u_e)` on each edge whose child
  is internal. Pendant edges may have zero variance.
- A fixed unknown integer root length **`m ≥ 1`** and iid uniform root signs.

Every rooted indel edge is identified. If the root has at least three children,
every individual substitution correlation is also identified. At a degree-two
root the selected moments determine the product of its two correlations;
all other correlations are individually recovered. This is a characterization
of these moments, not a claim of equal complete sequence laws under that gauge.
Zero substitution lengths are allowed because length moments identify topology.

## Explicit observable inverse

For a leaf string define `L = length`, `S = N₊−N₋`, `Q = (S²−L)/2`,
and `T = L*S`. **Q sums all unordered position pairs; it is not a contiguous
two-mer contrast.** All four are functions of length and one-mer counts.

Use the `n` means `M_i = E[L_i]` and five moments per unordered pair:
`W_ij = E[L_i L_j]`, `C_ij = E[S_i S_j]`, `D_ij = E[Q_i Q_j]`,
`Z_ij = E[T_i S_j]`, and `Z_ji = E[S_i T_j]`.
For `v = LCA(i,j)`:

```text
r_ij = (W_ij − M_i*M_j) / (M_i*M_j) = Var(L_v)/M_v²
M_v  = 1 / (1 + r_ij − 2*D_ij/C_ij²)
B_vi = Z_ij/C_ij − M_i*(1 + r_ij)
```

Along an internal edge `w→v`, normalized length variance increases strictly:

```text
r_v − r_w = [p_e(1−p_e)+u_e(1−u_e)] / [(p_e+u_e)² * M_w] > 0.
```

Thresholding the pair matrix therefore recovers the entire rooted hierarchy.
The root has height zero and its mean is the unknown fixed length `m`.
For any leaf `i` below edge `w→v`, put `B_vi = 0` if `v=i` is a leaf. Then:

```text
p_e = 1 − (B_wi − B_vi)*M_v/M_i
u_e = M_v/M_w − p_e
ρ_path(i,j) = C_ij / [M_LCA(i,j) * product of p_e on the leaf-to-leaf path]
d(i,j) = −log ρ_path(i,j).
```

The distance contains only substitution attenuation. Positive triple and
quartet cross ratios recover squared edge correlations on the root-suppressed
tree. The inverse uses polynomially many arithmetic operations in leaf count.
This is an exact population algorithm, not a statistical performance claim.

## Formal proof and checks

The new Lean modules derive one-edge regressions, conditional iid-uniform
outputs, arbitrary-path identities, and full-tree pair marginalization from
explicit finite distributions of emitted `List Bool` strings. No LCA moment
equation is assumed as a hypothesis of the observed-moment inverse targets.

`TreeObservedRecovery.lean` plugs those actual moments into the ancestral-length,
path-intercept, survival, insertion and substitution inverse formulas.
`TreeTopology.lean` proves hierarchy recovery for arbitrary finite leaf sets.
`TreeTopologyObserved.lean` now composes the actual joint tree law with that
reconstruction: `recoverHierarchy_from_actual_tree` reads only observed length
moments and returns the full clade family. Its structural certificate supplies
route/context/path relations; strict heights and covariance identities are
proved, not assumed. Automatic construction of that certificate and global
selection of every edge witness remain outside the source. The paper records
this exact scope; it does not claim one verified all-parameter executable.
Source review is not Lean elaboration or kernel verification.

Exact literal-string checks pass:

- **10 tree reconstructions**: stars, balanced trees, caterpillar, multifurcation,
  root lengths one/two, and two insertion-probability-one boundary cases.
- **19,490 weighted emitted strings**, 331 edge regressions and 55 pair moments.
- **102 recovered indel parameters**, 55 substitution paths and 45 substitution edges.
- A selected-moment binary-root gauge check and rejection of inconsistent
  path correlations and mixed-moment intercepts.

The earlier suite also checks 66 two-leaf cases, 169,752 conditional emitted
string records, 768 indel-label cases, and nine known-length star inversions.

## Supporting overlapping-window results

The appendices retain the exact two-leaf law for the contiguous contrast
`F_k(y) = sum of sign products over all overlapping k-mers`:

```text
A = p₁ p₂ ρ₁ ρ₂
H = (1−u₁)(1−u₂)
d = H(1−p₁)(1−p₂)
D_m(d) = sum over 0 ≤ i < j < m of d^(j−i−1)
E[F₁(Y₁) F₁(Y₂)] = m A
E[F₂(Y₁) F₂(Y₂)] = A² H D_m(d).
```

Shared-deletion gaps must be counted: separated originals can become adjacent
in both leaves. Length means/variances identify unordered `{p_j,u_j}` pairs;
the paper characterizes every feasible labeling, gives a substitution-product
collision, and proves three leaves resolve it when the prescribed root length
is at least two and `u_j<1`. These restrictions concern this supporting inverse,
not the new tree theorem.

## Prior work and remaining questions

[Daskalakis–Roch (2013)](https://doi.org/10.1214/12-AAP852) already use centered
sign regressions, fork covariances and alignment-free reconstruction under indels.
[Xue–Legried–Fan (2024)](https://arxiv.org/abs/2410.09620) already establish joint
root/tree/rate identifiability from length and one-mer moments under binary TKF91.
[Hera et al. (2025)](https://doi.org/10.4230/LIPIcs.WABI.2025.16) and their
[2026 article](https://doi.org/10.1186/s13015-026-00299-9) give rate estimators for
a geometric insertion model with known input sequences.

The proposed addition is the degree-four ancestral-mean inverse and degree-three
mixed intercept, combined to identify branch-specific finite-channel indel
parameters and pure substitution distances with a hidden iid root. General
moment identifiability and centered-correlation methods are not claimed as new.
Targeted searches found no direct duplicate of the combined scoped formulas;
exhaustive priority review remains pending. See [the source audit](docs/source-audit.md).

Population identifiability does not establish consistency from one growing
sequence ([Fan–Legried–Roch, 2022](https://doi.org/10.1214/22-AAP1805)). Replicated
independent loci must share the tree, root length and parameters. Finite-sample
inference, nonuniform composition, other insertion-count laws, and zero-variance
internal edges remain open here. The theorem resolves its stated finite-channel
population model, not every indel model in the original research direction.

## Reproduce and use

```sh
python3 checks/verify_tree.py
python3 checks/tree_reconstruct.py checks/tree_example_moments.json
python3 checks/verify.py
python3 checks/verify_two_leaf.py
python3 lean/scripts/audit.py
```

The tree program reads exact rational JSON as illustrated in
`checks/tree_example_moments.json`; its output is saved in
`checks/tree_example_reconstruction.json`. It checks compatibility rather than
silently fitting infeasible empirical moments. Logarithms are display values;
all inverse parameters and products use exact fractions.

Supporting prototypes:

```sh
python3 checks/estimate_two_leaf.py --ancestor-length 200 leaf_pairs.tsv
python3 checks/estimate.py observed_ancestor_pairs.tsv
```

For future kernel checks, the project pins Lean/Mathlib `v4.37.0-rc1`:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/IndelMoments/comparator.json
```

These commands have not run. Challenge imports only Mathlib and copies source
definitions; Solution imports the proof library. The prepared archive is
[submission/indel-moments-palomar.zip](submission/indel-moments-palomar.zip), with
SHA-256 in `submission/SHA256SUMS`. Palomar project path:
`allman2017-statistically.1-indel-correction/lean`. No submission has been made.

## Layout

| Path | Contents |
| --- | --- |
| `docs/` | Paper, source audit, verification boundary |
| `TreeLaw.lean`, `TreeChannel.lean` | Literal finite string channel and regressions |
| `TreeUniform.lean`, `TreeFork.lean` | Uniformity and derived pair moments |
| `TreeMarginal.lean` | Entire generated leaf law and pair marginalization |
| `TreeRecovery.lean`, `TreeObservedRecovery.lean` | Inverses on actual moments |
| `TreeTopology.lean`, `TreeTopologyObserved.lean` | Arbitrary-size hierarchy recovery from actual tree moments |
| Other `lean/IndelMoments/` modules | Supporting overlapping-window and star results |
| `lean/palomar/IndelMoments/` | Independent Challenge/Solution and v0.4 metadata |
| `checks/` | Rational reconstruction, exact enumeration, older diagnostics |

All named Lean modules are under `lean/IndelMoments/`. The-Anh Vu-Le directed
the work. OpenAI ChatGPT agents developed the proposed mathematics, manuscript,
proof drafts and checks. Apache-2.0, following the repository license.
