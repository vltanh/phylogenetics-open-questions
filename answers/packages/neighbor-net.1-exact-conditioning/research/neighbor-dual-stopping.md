# NeighborNet optimizer route: stopped after bounded investigation

Date: November 29, 2026. This is a stopped research route recorded with PR #347,
not an additional theorem or general optimizer claim. The paper and Lean
targets retain their previous scope; the broader question remains Partial.

## Established sparse formulation

Write `B=A^{-1}`, `b=Bd`, `H=BB^T`. The standard NNLS dual, parametrized by
the nonnegative dual gradient `s`, is

`min_{s>=0} q(s) = (1/2)||B^T s||² + b^T s`.

Its gradient is `w=b+Hs`; dual KKT is exactly `s>=0`, `w>=0`, `s_i*w_i=0`.
The recovered fitted distances are `d+B^T s = A w`. Thus this is also the
Euclidean projection of the data onto the local cone `{z: Bz>=0}`. The
constraints are the classical cyclic four-point inequalities, including
the adjacent-index inequalities for trivial splits.

The proved compound identity gives
`H=(1/4) C₂(L)`, where `L=CC^T` is supported on the diagonal and cyclic
neighbors. For a row indexed by `{i,j}`, a potentially nonzero column is
an unordered pair drawn from `N(i) x N(j)`, with each neighborhood having
at most three elements. Therefore each row of `H` has at most nine nonzero
entries. Each row of `B` has at most four. These statements include wrap
and coincident-index cancellations. For `n>=3`, `H_ii=3/4` for cyclically
adjacent boundary pairs, and `H_ii=1` otherwise; for `n=2`, `H=[1]`.

Consequently an exact coordinate minimization is

`s_i' = max(0, s_i - w_i/H_ii)`, followed by `w += (s_i'-s_i) H[:,i]`.

It takes constant arithmetic work with the sparse gradient cache. A whole
cyclic sweep takes `O(n²)` arithmetic and storage. Alternatively maintain
`z=d+B^T s`; compute `w_i=B_i z` and update at most four entries of `z`.
The latter is exactly the local Dykstra/Hildreth projection formulation.

The scalar update decreases `q` by at least
`(H_ii/2)*(s_i'-s_i)²`. Positive definiteness makes level sets bounded.
Summability of squared updates implies that updates tend to zero; in a
fixed cyclic sweep every subsequential limit is a fixed point of every
coordinate minimizer, hence satisfies KKT. Uniqueness then gives global
convergence. This classical argument supplies convergence to any positive
tolerance, not finite exact termination at tolerance zero.

At any iterate, clip `w` to `w_+`, retain `s>=0`, and use `y=B^T s` in the
existing exact primal-dual certificate. This gives a valid stopping bound
without a heuristic projected-gradient threshold. The gap tends to zero.

Independent exact rational checks covered n=2,...,12, 220 coordinate
updates and 12,298 Hessian entries, including support/diagonal formulas,
the maintained invariant, coordinate KKT, and the descent inequality.
Reproduce with `python3 research/verify_sparse_dual.py`; results:
`neighbor_dual_exact_results.json`. These finite checks supplement,
not replace, the preceding all-order arguments.

## Prior art and novelty boundary

- Bryant and Huson (2023), DOI
  <https://doi.org/10.3389/fbinf.2023.1178600>, §§4.1–4.2: quadratic matrix
  products and primal active-set/CGNR, gradient projection, and APGD.
- Fast-nnt (2026), DOI <https://doi.org/10.1093/bioinformatics/btag577>:
  Rust implementations of the SplitsTree active-set and CG approaches.
- Hütter, Mao, Rigollet and Robeva, *Estimation of Monge Matrices* (2019),
  <https://arxiv.org/abs/1904.03136>, §4.1 Algorithm 4: explicitly gives
  constant-local-work Dykstra updates on adjacent four-point inequalities
  for the anti-Monge projection problem, with observed deterioration of
  convergence as the dimensions grow.

Both search engines were used for NeighborNet/dual/coordinate descent,
Kalmanson/projection/least squares, and Monge projection. Primary full
texts were inspected. No explicit circular NeighborNet specialization was
found, but the optimization mechanism and local-update idea are already
classical. A claim of inventing sparse local Dykstra/CD would be incorrect.

## Bounded benchmark and its limitations

Included research code: `neighbor_dual_bench.cpp`; raw output:
`neighbor_dual_bench.csv`. Both the sparse cached-gradient solver and the
reference primal APGD were compiled together with `g++ -O3 -std=c++17`.
APGD uses the exact spectral step size and the 2023-style adaptive restart.
All A/A^T products use quadratic prefix sums; neither solver forms dense A.

Completed cases use n=16,32,64, seeds 1,2,3, and three synthetic families:
unit trivial splits (star), independent split inclusion with probability
4/n and uniform positive weights (sparse network), and all split weights
uniform in [0,1] (dense network). Add independent Gaussian noise with
standard deviation 5% of the noiseless distance RMS, then clip distances
to nonnegative values. Both start from the same feasible candidate
`max(Bd,0)`; the dual state is initially `s=0`. Both check the same
primal-dual gap routine after the first step and then every ten steps,
targeting `G <= 1e-8 ||d||²`. APGD needs two extra matrix products at a check
to construct its dual-feasible candidate; the dual solver already carries
one. This difference in certificate construction is included in timings.
Model construction and initial-state calculation are excluded for both.

Median solver seconds across the three fixed seeds (one timing per case):

| n | Family | Cached dual CD | Reference APGD | Dual converged |
|---:|---|---:|---:|---:|
| 16 | Star | 0.000665 | 0.00135 | 3/3 |
| 16 | Sparse network | 0.0000982 | 0.00166 | 3/3 |
| 16 | Dense network | 0.0000212 | 0.00178 | 3/3 |
| 32 | Star | 0.0705 | 0.0319 | 3/3 |
| 32 | Sparse network | 0.00294 | 0.0348 | 3/3 |
| 32 | Dense network | 0.000607 | 0.0294 | 3/3 |
| 64 | Star | 2.72 (cap) | 0.510 | 0/3 |
| 64 | Sparse network | 0.0541 | 0.320 | 3/3 |
| 64 | Dense network | 0.0240 | 0.391 | 3/3 |

At n=64 the star cases exhausted 100,000 sweeps with gap/tolerance ratios
2.90, 13.24 and 7.71. Their failures are preserved. The four-entry distance
variant follows the same iterates and was slower than the cached-gradient
variant here. An optional n=128 run had begun before the scope was narrowed;
it was interrupted, and its two partial capped star rows remain in the raw
CSV but are not used in the table. Submillisecond measurements are noisy.
These are diagnostic synthetic comparisons, not a production fast-nnt
benchmark or a reproducible hardware performance claim.

## Why this route is parked

The Hessian's condition number remains `kappa(A)^2=Theta(n^4)`. It has
positive off-diagonal entries for every n>=4 (for example, the entry
between pairs (0,2) and (1,3)), so ordinary M-matrix obstacle/min-cut
arguments do not apply. Active supports need not have a universal simple
geometry: any complementary support pattern can be prescribed by choosing
nonnegative w,s with disjoint support and setting `d=Aw-B^T s`.

The sparse solver is a potentially useful complementary implementation,
but its classical overlap and poor star-case behavior do not settle the
original request for a generally improved optimizer. No new global
iteration bound, robust preconditioner, exact finite-termination algorithm,
or production advantage was established. The existing spectral/certificate
result is retained; this optimization route is parked to prioritize the
new exact hardness question.
