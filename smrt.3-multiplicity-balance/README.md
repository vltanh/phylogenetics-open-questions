# Exact balance and an efficient multiple-individual repair for SMRT

Partial response to catalogue question **`smrt.3`** (DeGiorgio–Degnan, 2010).

Raw pooling of every individual pair can make different species pairs use
different mixtures of loci. This package characterizes exactly when that
published shortcut has a uniform clock-CFN species-triple guarantee, gives
a physical counterexample for every violation, and supplies an efficient
common-weight alternative using every individual.

## Results

For fixed positive sample counts `n[a,l]` and complete locus lengths `k[l]`,
the published pooled distance has locus weights

\[
\alpha_{ab,l}=\frac{k_l n_{a,l}n_{b,l}}{\sum_t k_tn_{a,t}n_{b,t}}.
\]

With at least three species, its pair profiles are universally safe for all
rooted-triple comparisons **if and only if the count matrix has positive
rank one**, equivalently `n[a,l] = u[a] v[l]` for positive factors. This
allows unequal counts; their species ratios must stay constant across loci.

Every unequal pair of profiles `p,q` has a constructive ordinary MSC+CFN
counterexample. Put `δ = TV(p,q)`, use pair-coalescence rate one, terminal
age `log 2`, internal branch `δ/3`, and just two clock-CFN decay rates:
rate two where `p_l > q_l`, rate one elsewhere. The wrong comparison wins
by at least `δ/24` at the population level.

The quantitative certificate is also exact. If each locus has cross
mismatch `u_l ∈ [γ,D]` and sister advantage `g_l ∈ [γ,u_l]`, then the
minimum pooled cross-minus-sister margin is

\[
\gamma-(D-\gamma)\operatorname{TV}(p,q).
\]

The extremal profile attains this expression, including a tie at equality.

For the repair, each species' allele counts at a site give the tensor
`N_a(x) N_b(y) N_c(z)`. Contracting it against **any** finite-alphabet score
is exactly the sum over all individual triples. Thus it evaluates the
shared-parameter all-individual composite log likelihood without enumerating
individual combinations. Its pair marginals share weights proportional to
`k_l n[a,l] n[b,l] n[c,l]`; equal-locus weights are also available. Common
weights preserve the correct population pair for arbitrary positive
locus-specific clock-CFN rates under the stated constant-coalescence model.

An independent-locus tail bound permits arbitrary dependence among all
individuals and sites within each locus. It does not count reused
individuals as independent genealogies.

## Practical program

Python's standard library is sufficient:

```sh
python3 pool.py examples/alignment.json
python3 pool.py examples/alignment.json --mode equal_locus
python3 checks/verify.py
python3 lean/scripts/sync_targets.py --check
```

`pool.py` accepts complete binary alignments with positive individual counts
at each locus. It reports the count-balance diagnostic, raw pair profiles,
exact repaired pattern tables and pair mismatches, and closest-pair rooted
triples. Classical BUILD combines compatible triples and reports
incompatibility otherwise. The program does not optimize a general ML
model or implement a new conflicting-triplet supertree method.

`examples/reversal.json` records an exact **population expectation**
counterexample. Its true triple is `((A,B),C)`, but raw pooling gives

\[
d_{AC}=799/2048<d_{BC}=1733/4096<d_{AB}=119/264.
\]

The common-weight repair gives `d_AB = 5/12` and
`d_AC = d_BC = 1733/4096`, a correct gap of `79/12288`. The supplied
alignment JSON is a separate finite input demonstration, not a claim that
these expected rational mismatches were observed in an alignment.

## Scope and prior work

Sampling counts, locus lengths and weights are deterministic and fixed
independently of the observations. Every species is present at every locus;
pair-specific missing sites and adaptive ascertainment are not covered.
The physical characterization uses clock-CFN substitution and a constant
pair-coalescence rate. The tensor identity itself holds for every finite
alphabet and score.

The [original SMRT paper](https://doi.org/10.1093/molbev/msp250) proposed the
multiple-individual question. The
[2014 pine study](https://doi.org/10.1186/1471-2148-14-67) already applied
multiple-individual SMRT, and its equation (1) is the pair-pooling target
here. Sampling more individuals, generic locus weighting, and NTS are
established ideas. The new claim is the full count-profile characterization
with constructive MSC necessity, its sharp robustness certificate, and the
explicit contraction-based repair. See [selection notes](docs/SELECTION.md)
for the novelty screen and [formal scope](docs/SCOPE.md) for exact boundaries.

The shared-parameter composite score differs from independently fitting
every individual triple and then amalgamating those estimates. This result
addresses weighting and computation; it does not close all aspects of the
original question.

## Evidence and files

| Component | Status |
|---|---|
| [Manuscript PDF](docs/paper.pdf) and [LaTeX](docs/paper.tex) | Complete research draft |
| Sharp TV certificate | 1,000 exact rational scenarios |
| Count characterization | 729 exact count designs |
| Physical reversal | One exact rational example; 299 numerical two-rate scenarios |
| Histogram contraction | 300 exact tensor-vs-enumeration scenarios |
| Full alignment pooling | 200 exact cases |
| Independent-locus tail | 100 numerical finite-distribution checks |
| Lean proof library | Source reviewed, no admissions or custom axioms in library source |
| Independent Palomar specifications | 22 targets, definitions and headers synchronized |
| Lean compilation, kernel acceptance, runtime axiom audit, Comparator, NanoDa | **Not run** |

The Challenge's 22 intentional proof holes specify the tasks independently;
the proof library and Solution contain none. Source-level checking and
finite examples do not establish Lean kernel acceptance or specialist
review. [SUBMISSION.md](SUBMISSION.md) provides the handoff instructions.
