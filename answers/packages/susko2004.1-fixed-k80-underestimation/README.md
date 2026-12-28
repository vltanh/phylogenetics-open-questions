# Underestimation and spectral bounds for fixed K80, HKY85 and TN93 distances

**Question:** `susko2004.1`, Susko, Inagaki and Roger (2004), p. 1634,
[DOI 10.1093/molbev/msh159](https://doi.org/10.1093/molbev/msh159).

**Scope: partial answer.** The fixed-K80 case is proved for every nonnegative
transition/transversion exchangeability ratio. The unequal-frequency result covers fixed
HKY85 with `κ ≥ 1` and fixed TN93 with both transition exchangeabilities at least the
transversion exchangeability. All results allow arbitrary probability distributions of
nonnegative site rates with finite mean one, including continuous laws and invariant sites.

## Results

| Fixed model | Assumptions | Certified conclusion |
| --- | --- | --- |
| K80 | `κ ≥ 0`; positive observed spectral coordinates | Every positive local/global optimum lies between two spectral logarithms. |
| K80 with rate variation | Any nonnegative mean-one rate law | No positive population-likelihood optimum overestimates the true distance. |
| HKY85 | Arbitrary strictly positive fixed base frequencies, `κ ≥ 1` | Every positive local/global population optimum satisfies `s* ≤ −log B ≤ t`. |
| TN93 | Arbitrary strictly positive fixed base frequencies; independent `κ_R, κ_Y ≥ 1` | The same transversion-based upper bound holds. |

Here the transversion exchangeability is normalized to one; the `κ` parameters
are exchangeability ratios, not ratios of observed transition and transversion counts.
Frequencies and exchangeabilities stay fixed while fitting distance.

### K80: a bracket from empirical pattern counts

Set `m=(κ+1)/2`. From the fractions of identical pairs, transitions and transversions,
form `B=1−2·p_transversion` and `C=p_identical−p_transition`.
If `0<B<1` and `0<C<1`, **every positive local or global likelihood optimum lies between**

`−log B` and `−log C / m`.

This gives a search interval without a unimodality assumption. These are scaled time units;
multiply both endpoints by `(κ+2)/4` for expected substitutions per site.

### Unequal-frequency HKY85/TN93: a population upper bound

Let `p=π_A+π_G`, `q=1−p`, and let `p_V` be the population transversion probability.
For either covered model,

`B=1−p_V/(2pq)` and **`s* ≤ −log B ≤ t`**.

The proof decomposes the actual sixteen-cell likelihood score into the between-class
binary channel and two within-class binary channels. Jensen's power inequality orders
their observed and fitted correlations. Beyond `−log B`, the first channel score is
strictly negative and the other two are nonpositive.

The rate law can be finite, countable, continuous, or mixed. It needs no density,
bounded support, or second moment. The true distance may be zero; in that case the theorem
rules out a positive maximum. No existence or uniqueness assertion is used.

For arbitrary unequal-frequency empirical pair counts, the three spectral-coordinate
model and power inequalities need not hold. The transversion bound is consequently
a population bound, or a deterministic certificate for coordinates satisfying those
conditions. It is not an unconditional finite-sample bound.

## Model and physical units

The Lean model explicitly constructs the reversible four-state semigroup, proves its
generator is TN93, specializes it to HKY85, differentiates its actual stationary pair
likelihood, and integrates its entries over the rate law. The likelihood omits only the
root-frequency term, which is constant in distance.

With `x=π_A/p`, `y=π_C/q`, `a_R=q+κ_R p`, and `a_Y=p+κ_Y q`, the
mean substitution rate in the chosen time scale is

`ν=2[pq+p(a_R−q)x(1−x)+q(a_Y−p)y(1−y)] > 0`.

Thus multiplying either side of a distance comparison by `ν` gives the same comparison
in expected substitutions per site.

## Files

- [Manuscript](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Canonical definitions](lean/FixedK80/Defs.lean).
- K80: [score and bracket proof](lean/FixedK80/Main.lean),
  [stochastic model](lean/FixedK80/Model.lean),
  [arbitrary probability laws](lean/FixedK80/Probability.lean).
- HKY85/TN93: [Laplace bounds](lean/FixedK80/Laplace.lean),
  [power Jensen inequality](lean/FixedK80/LaplacePower.lean),
  [binary-channel algebra](lean/FixedK80/HKYCore.lean),
  [concrete model bridge](lean/FixedK80/HKYModel.lean),
  [population optimum bounds](lean/FixedK80/HKY.lean).
- Independent exact checks: [combined entry point](checks/verify.py),
  [unequal-frequency checker](checks/verify_tn93.py).
- Palomar: [challenge](lean/palomar/FixedK80/Challenge.lean),
  [solution](lean/palomar/FixedK80/Solution.lean),
  [metadata](lean/palomar/FixedK80/formalization.yaml),
  [comparator configuration](lean/palomar/FixedK80/comparator.json).

## Verification

The project pins Lean `v4.37.0-rc1` and Mathlib in its manifest. On a fresh checkout:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/FixedK80/comparator.json
cd ..
python checks/verify.py
```

Verified on 29 November 2026 in [CI run 46280863171, FixedK80 job](https://github.com/vltanh/phylogenetics-open-questions/actions/runs/46280863171/job/141402479011),
at source commit `ead7bd59004a66c86b2b05e3d64bafd25ab99650`:

- The complete Lean project builds.
- The production audit checks **233 declarations**, including `FixedHKY` declarations
  defined in `FixedK80` modules, and allows only `propext`, `Classical.choice`, and `Quot.sound`.
- All **eleven** Challenge/Solution statements pass the strict comparator.
- Both the **NanoDa kernel** and the **Lean default kernel** accept the submitted solutions.
- The independent exact checks pass all **324 cases**.
- The manuscript builds in the paper job; the committed nine-page PDF was visually reviewed.

The independent checker passes **108 K80 cases and 216 HKY85/TN93 cases**, using
`fractions.Fraction` throughout. It checks concrete generators, mean-rate normalization,
stochasticity, reversibility, the semigroup and mixture identities, transversion recovery,
power-moment ordering, and equality of the full matrix and channel scores. These checks
supplement the general Lean proof.

The standalone Challenge contains eleven intentional `sorry` obligations.
The proof library and Solution contain none. The comparator remains fully strict,
and shared definitions appear in exactly the same order in production and Challenge.
The package is prepared for submission review; no Palomar submission has been made.

## Coverage and remaining work

The manuscript's theorem maps identify the corresponding Lean declarations. An independent
agent checked the paper against the model and theorem statements, including the arbitrary
rate-law assumptions and the boundary at true distance zero.

The original question is not closed. For unequal stationary frequencies, the cases
`κ<1` in HKY85, or a transition exchangeability below one in TN93, remain unresolved here.
The power-convexity step used by this proof does not supply the necessary ordering in that
range. No counterexample is asserted. PAM and other empirical amino-acid rate matrices
also remain outside the proved scope. Fitting frequencies or exchangeabilities jointly
with distance is a different optimization problem.

The proof, code, exact checks and manuscript were developed with OpenAI Codex. The results
are research drafts awaiting human review; no author endorsement has been obtained.
