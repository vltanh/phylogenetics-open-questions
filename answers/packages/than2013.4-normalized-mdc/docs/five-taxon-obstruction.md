# Five-taxon obstruction: exact computation, formal proof pending

The four-taxon correction does not appear to extend directly to the same globally
normalized five-taxon objective. The exact rational enumeration in
`checks/explore_five_taxa.py` produces a positive-branch counterexample. This is an
exploratory computational result, **not a Lean-verified theorem**, and is not included
among the paper's formal theorem claims or Palomar targets.

## Criterion and model

For the 105 rooted binary trees on labels 0,1,2,3,4, define

- `diameter(g) = max_s dc(g,s)`, with the maximum over all 105 species candidates;
- `mean(s) = (1/105) sum_g dc(g,s)`, with the sum over all 105 gene topologies;
- `loss(g,s) = dc(g,s) / (diameter(g) * mean(s))`.

The script computes every diameter and mean from the tree definitions and cost
function. It does not assume shape-based formulas for them. As a check, diameters
are 6 for the 60 caterpillars and 5 for the other 45 topologies.

There is one sampled gene lineage per species. The species tree is

`T = (((3,4),2),(0,1))`.

Every one of its three internal branches has survival probability `r = 99/100`,
equivalently the positive finite coalescent length `-log(99/100)`. The gene law is
calculated by independent Kingman merging in the two descendant populations and
uniform merging-pair choices in the ancestral population. All 105 gene probabilities
are positive and their sum is exactly one.

For reproducibility, the probability associated with a particular ordered path of
`j` mergers from `k` lineages in a branch with survival `r` is computed by

\[
q_{k,j}(r)=\sum_{i=0}^j
\frac{r^{\lambda_{k-i}}}
{\prod_{h\ne i}(\lambda_{k-h}-\lambda_{k-i})},
\qquad \lambda_m=\binom m2.
\]

This is the finite convolution of the distinct exponential waiting rates along the
path. The code sums over every unordered merging-pair choice at every step, then
combines independent daughter-population states. All arithmetic uses Python
`fractions.Fraction`; no floating-point sampling or Monte Carlo approximation is used.

## Exact witness

Take the false caterpillar

`C = ((((3,4),2),1),0)`.

The computed population scores are

\[
E[\operatorname{loss}(G,T)]
=\frac{284529257683}{1600000000000},
\qquad
E[\operatorname{loss}(G,C)]
=\frac{706018294419}{4000000000000}.
\]

Their difference is strictly positive:

\[
E[\operatorname{loss}(G,T)]-E[\operatorname{loss}(G,C)]
=\frac{10609699577}{8000000000000}>0.
\]

Thus the exact computed five-taxon law gives the false caterpillar a better
population score. This does not affect the proved quartet theorem: applying a
quartet procedure to restrictions and applying a globally normalized five-taxon
cost are different estimators.

## Boundary diagnostic

At the fully collapsed five-taxon star, the same calculation gives three different
expected normalized scores, according to the candidate's rooted shape:

| Candidate shape | Number of labeled topologies | Uniform mean cost | Expected normalized score |
|---|---:|---:|---:|
| Caterpillar | 60 | 4 | 161/900 |
| Balanced four-leaf subtree plus outgroup | 15 | 118/35 | 637/3540 |
| Three-leaf subtree versus a cherry | 30 | 16/5 | 521/2880 |

The positive-branch example above turns this boundary discrepancy into an explicit
interior witness.

## What remains to formalize

A Lean certificate should construct the 105 canonical topologies, verify their
coverage, derive this five-taxon finite categorical law from the merging-event
kernel, verify the diameter and uniform-mean normalizers, and check the exact
expectation gap. The current quartet Lean modules do not establish these five-taxon
facts. The script and the numbers are recorded to make that next step reproducible.

Run:

```sh
python3 checks/explore_five_taxa.py
```
