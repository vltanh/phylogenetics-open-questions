# Continuous placement uncertainty for arbitrary edge distributions

**Question:** `pplacer.1` (2010). **Status:** partial answer and extension of the existing uniform-segment package. **Verification:** mathematical and Lean source review, 247 exact rational checks, and 15 literal Challenge/Solution statement comparisons; **Lean compilation, kernel checking, and the Palomar comparator have not been run for this extension**.

The original [pplacer paper](https://doi.org/10.1186/1471-2105-11-538) already integrates attachment position and pendant length for edge posterior probabilities (Eq. 1). Its suggestion after Eq. 4 concerns retaining position uncertainty **inside EDPL**, instead of moving each edge's posterior mass to a representative point.

The earlier package handles mixtures of uniform segments and vertex atoms. This subproject allows **every Borel probability law on each bounded edge**, including nonuniform continuous densities, singular laws, and atoms. It does not infer those distributions from sequence data.

## Result

Let edge `e` have length `L_e`, posterior mass `p_e`, and conditional attachment law `μ_e`. Define its coordinate mean and Gini mean difference by

\[
m_e=\int x\,d\mu_e(x),\qquad
g_e=\iint|x-y|\,d\mu_e(x)d\mu_e(y).
\]

If `D_mean` is the expected pairwise tree distance after replacing each law by its **mean**, then the exact continuous expected distance is

\[
\boxed{D=D_{\rm mean}+\sum_e p_e^2g_e.}
\]

Moreover,

\[
0\le D-D_{\rm mean}\le
\sum_e p_e^2\frac{2m_e(L_e-m_e)}{L_e}.
\]

Both endpoints are attainable with the same masses and means: point masses at the means attain the lower endpoint; appropriately weighted mixtures of the two edge endpoints attain the upper endpoint. Thus masses and means alone cannot determine continuous EDPL, and the displayed interval is best possible for that information.

When all occupied edge lengths are at most `h` and the posterior masses sum to one, the loss is at most `h/2`. Half the mass at each endpoint of one length-`h` edge attains this bound. The earlier `h/3` bound uses the narrower uniform-segment assumption; `h/2` is the sharp certificate for arbitrary laws.

Normalized EDPL divides all these distances and bounds by the positive total reference-tree length.

### Comparison with existing pplacer representatives

The conditional mean is generally different from the maximum-likelihood attachment point used by pplacer. The centroid lower bound does **not** say that pplacer's existing point EDPL always underestimates continuous EDPL.

For any chosen representatives `r_e`, including likelihood modes, the draft additionally proves

\[
|D_{\rm mean}-D_r|\le 2\sum_e p_e|m_e-r_e|.
\]

Combining this displacement bound with the exact Gini correction gives a certified comparison once the conditional means are available.

## Paper, proof, and exact boundary

[Draft paper](docs/paper.pdf) · [LaTeX source](docs/paper.tex) · [Lean definitions](lean/EdgeSpread/Defs.lean) · [Interval proofs](lean/EdgeSpread/Interval.lean) · [Mixture proofs](lean/EdgeSpread/Main.lean) · [Representative comparison](lean/EdgeSpread/Representatives.lean)

The Gini quantity in Lean is a literal integral against `μ.prod μ`. Bounded support proves coordinate integrability; integrability of coordinate differences and products follows from Mathlib. The key inequality is

`L |x−y| ≤ L(x+y)−2xy` for `x,y ∈ [0,L]`.

Integrating against independent copies yields the sharp bound. The proof never replaces the desired bound or integral evaluation by an assumption.

For the tree-wide statements, the formal input is an explicit affine-edge representation:

- On the same edge, distance is `|x−y|`.
- On distinct edges, distance is `c_ef + a_ef x + a_fe y`.

Every oriented geometric tree has this representation, with cross-edge slopes `±1`, because the path between two different edges uses fixed endpoints. The Lean statements prove the identities for this coefficient model, even for coefficient arrays not arising from a tree. A graph library, conversion from Newick, and correctness of the Python traversal are outside the formalization.

| Numbered paper result | Lean declarations |
| --- | --- |
| Lemma 1: chord majorant | `chord_bound` |
| Theorem 2: arbitrary-law interval bounds | `mean_mem_interval`, `gini_nonnegative`, `gini_upper` |
| Proposition 3: both sharp extremizers | `endpointLaw_probability`, `endpointLaw_support`, `endpoint_exact`, `dirac_exact`, `upper_attainment` |
| Theorem 4: exact compression | `spread_decomposition` |
| Corollary 5: sharp mean-information interval | `spread_bounds`, `mean_replacement_attains`, `endpoint_replacement_attains` |
| Corollary 6: mesh-size certificate | `spread_mesh_bound` |
| Theorem 7: arbitrary representatives | `representative_error` |

## Practical prototype

`checks/edge_spread.py` evaluates supplied edge distributions exactly with rational arithmetic. It accepts arbitrary finite mixtures of atoms and scaled Beta densities with positive integer shape parameters. This includes histograms, linear and higher-degree nonuniform densities, multimodal mixtures, overlapping intervals, and atoms. It therefore extends the earlier uniform-density prototype.

For each edge it computes three scalars: mass, first moment, and the unnormalized Gini pair integral. A postorder tree pass then needs a linear number of arithmetic operations in the number of edges. Distribution preprocessing and rational bit complexity are additional costs; no near-linear claim is made for unrestricted symbolic densities.

```sh
python3 checks/edge_spread.py              # Beta(2,1) on one unit edge
python3 checks/edge_spread.py input.json
python3 checks/verify.py                   # 247 exact rational cases
```

The default example has density `2x` on `[0,1]`: mean-point EDPL is `0`, continuous EDPL is `4/15`, and the best upper bound from its mean `2/3` is `4/9`.

JSON input uses `parent`, `length`, and `profiles`. Vertex `0` is the root; each parent precedes its children. `profiles[v]` describes the edge entering `v`, with `atoms` entries `[position,mass]` and `betas` entries `[lo,hi,a,b,mass]`. The root profile is empty. All lengths are positive except the zero root entry; contract zero-length edges first. Masses are nonnegative and sum to one, and rational values may be strings such as `"1/3"`. Coordinates run from proximal to distal. Vertex atoms may be assigned to any incident edge endpoint.

The independent checks compare the traversal against explicit quadratic path-distance sums on arbitrary trees, verify nonuniform continuous moments against a separate CDF integration oracle, and test both attaining distributions. The prototype is not extracted from Lean and is not formally verified.

## Reproduce and submit

The project pins Lean and Mathlib at `v4.37.0-rc1`.

```sh
cd lean
python3 scripts/sync_challenge.py --check
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/EdgeSpread/comparator.json
```

The source alignment command has been run; the Lean commands have not. They are supplied for kernel validation and submission preparation. The Palomar source package is complete at `pplacer.1-continuous-edpl/arbitrary-edge-distributions/lean`; it has an independent Challenge, matching Solution, comparator configuration, metadata validated against the official v0.4 schema, and enforcing axiom-audit script. It has **not** been submitted or accepted. The preceding uniform-segment package's successful CI does not validate this extension.

## Prior work and remaining work

Expected pairwise dissimilarity is classical ([Rao, 1982](https://doi.org/10.1016/0040-5809(82)90004-1)). [Evans and Matsen (2012)](https://doi.org/10.1111/j.1467-9868.2011.01018.x) already formulate spread placements as probability measures and exploit tree-integral representations. This draft claims neither that framework nor the elementary scalar Gini bound as a new general discovery. Its contribution to the catalogue is the arbitrary-law EDPL compression, its sharp information-loss certificates, a concrete nonuniform-density evaluator, and a matching Lean proof draft.

Still open in the broader direction: obtain conditional edge laws or certified moments from phylogenetic likelihood calculations at practical scale; certify a fitted density's error against the underlying posterior; integrate the summaries into placement software; assess computational cost and statistical calibration on data. A standard placement record containing only edge weights and representative points cannot recover the missing distribution.

Prepared with OpenAI ChatGPT agents at the maintainer's request. No independent human review, kernel verification of this extension, or novelty certification is claimed.
