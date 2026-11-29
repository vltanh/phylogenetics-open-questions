# Exact duplication placement by flow when speciation events are fixed

**Question:** `gorecki2011.2`, improving DrML on hard instances of maximum likelihood
reconciliation. **Status:** partial progress on the broad performance question;
an exact parameterized algorithm and a count-feasibility characterization.

The [paper](docs/paper.pdf) ([LaTeX](docs/paper.tex)) proves that, after choosing which
gene vertices are speciations, **gene ancestry adds no further restriction on the
attainable duplication-count vectors** beyond the individual allowed species
intervals. Any interval assignment can be rearranged into a reconciliation while
preserving every branch count. This removes exhaustive duplication placement from
that stage of DrML's search.

The result gives:

- Exact fixed-event count feasibility by capacitated bipartite matching, with a
  Hall obstruction when prescribed counts are impossible.
- Exact fixed-event optimization by minimum-cost flow for nonnegative,
  nonincreasing marginal count weights. Poisson likelihoods are included.
- An exact global algorithm using `2^k` flow problems, where `k` is the number of
  LCA-speciation candidates. Only the speciation choices are enumerated.
- A normalization sweep with at most one swap per duplication and quadratic
  ancestry/depth tests.
- Exact rational output and independently checkable residual-potential certificates.

For `n` gene vertices and `m` species vertices, a conservative bound for the
implemented flow method is `O(2^k n² m (n+m))` arithmetic/RAM operations and
`O(nm + (n+m)²)` working memory. Rational bit growth is not hidden in a claim of
constant bit cost. The optional complete audit output has exponential size.

## A hard instance of the original dynamic program

The [regression fixture](checks/hard_instance.json) uses

```text
species: ((a,b),c)
gene:    ((((b,(a,b)),c),c),(b,(b,b)))
means:   (3, 1/2, 9/2, 9/2, 15/2)
```

Means follow species preorder `(abc, ab, a, b, c)`. The literal source DP1
recurrence selects unrealizable duplication counts `(3,0,0,2,0)` and returns
`729/16`, after removing the common Poisson factor `exp(-20)`. The exact optimum
is `2187/64`; the DP overestimate is **4/3**. Four event choices suffice for the
flow solver. Both the true optimum and the DP gap are reproduced from independently
enumerated source DLS reconciliations. This demonstrates a real validation failure
of the original relaxation; it is not a benchmark against the original software.

The obstruction is explicit: there are seven internal gene vertices and only two
speciation candidates. The proposed five-duplication count vector forces both
candidates to be speciations. Then the duplication for `(b,(a,b))` can occupy only
species branch `ab`, whose proposed capacity is zero. This single gene is a Hall
witness. The exact optimum selects only the `(a,b)` cherry as a speciation and
uses counts `(4,0,0,2,0)`.

## Exact executable

Only Python's standard library is needed.

```sh
python3 checks/solve.py checks/example.json
python3 checks/solve.py checks/hard_instance.json --certificates
python3 checks/verify.py
```

Input trees are nested binary pairs with string leaf labels. Vertex IDs are
zero-based preorder indices. `means` provides one nonnegative rational Poisson
mean per species vertex, including the root stem; fractions can be strings.
Alternatively, `marginals` gives one nonincreasing nonnegative rational ratio list
per species vertex. Each row must have at least as many entries as internal gene
vertices. The returned score omits the branch baseline product, which is common
to every event choice. For Poisson inputs multiply by
`exp(-sum(means))` to recover the likelihood.

An optional `sigma` list fixes the selected speciation vertices. An additional
`counts` list instead requests exact feasibility of that fixed duplication-count
vector; counts must be nonnegative integers and total the number of duplications.
The ordinary count-feasibility mode does not depend on Poisson means.

For weighted fixed-event optimization, `positive_score_feasible: false` means
the optimum is zero. The solver still returns a **valid zero-score reconciliation**,
with a Hall certificate ruling out positive likelihood. A prescribed-count
request instead returns `feasible: false` when no reconciliation realizes its
counts. These are different conclusions.

`verify_fixed_certificate` reconstructs residual inequalities from the original
instance, event set, and primal assignment; it does not trust an externally
supplied residual-edge list. `--certificates` retains a certificate for every
event choice and therefore materializes an exponentially sized audit.

## Source correspondence

The source is [Górecki, Burleigh and Eulenstein (2011)](https://doi.org/10.1186/1471-2105-12-S1-S15).
We use its operational DLS semantics: descendants of a selected speciation must
lie strictly below it, and its child lineages enter opposite species daughters.
Algorithm DSR and the [public DrML implementation](https://github.com/ppgorecki/DrML)
enforce this convention. The source's abbreviated Definition 1 should not be read
as allowing descendants to be placed on their selected ancestor's speciation.

An allowed interval consists of ancestors of the gene vertex's LCA that lie
strictly below every selected ancestral speciation. Swapping an inverted ancestor
and descendant duplication preserves both intervals and every count. A strictly
decreasing depth potential proves that an ordered assignment exists. The Python
implementation constructs one directly with a preorder minimum-depth sweep.

The [source and novelty audit](docs/AUDIT.md) credits the original model, its later
DrML implementation, Hall's theorem, and established flow algorithms. It also
records why the initially considered continuous-time probability-update question
`doyon2012.6` was parked. That different model is not solved by this package.

## Lean and Palomar

The [canonical definitions](lean/DrMLFlow/Defs.lean) describe actual binary gene
addresses, leaf labels, and the universal LCA property. They do not assume an
ordering oracle or the count-preserving result. The [Challenge](lean/palomar/DrMLFlow/Challenge.lean)
imports only that theorem-free definitions file. The [Solution](lean/palomar/DrMLFlow/Solution.lean)
has the same nine signatures and supplies proofs from the library.

| Paper | Main Lean declarations |
| --- | --- |
| Theorem 1: source/interval bridge | `source_interval_equivalence` |
| Theorem 2: uncrossing and exact counts | `interval_assignment_uncrossing`, `exact_count_feasibility` |
| Theorem 3: arbitrary count objectives | `objective_value_preserved`, `fixed_event_optimum` |
| Theorem 4: slots and Poisson ratios | `prefix_slots_dominate`, `poisson_ratios_antitone`, `poisson_ratio_product` |
| Theorem 5: residual certificate | `residual_cycle_bound` |

**Lean status: source-reviewed proof drafts, uncompiled.** No kernel verification,
Comparator run, human proof review, source-author endorsement, or Palomar
acceptance is claimed. There are no proof admissions outside the intentional
Challenge placeholders. The formal core follows the paper's potential argument;
the preorder implementation, flow algorithm, runtime bounds, and finite hard
fixture are not extracted verified programs. Hall and flow theorems are cited
background. The weight/certificate targets use rational coefficients; the count
reduction and objective-transfer targets allow arbitrary count objectives.

Ready-to-run validation commands are supplied, although Lean execution was not
requested and has not been performed:

```sh
cd lean
python3 scripts/check_statements.py
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/DrMLFlow/comparator.json
```

Lean and Mathlib are pinned to `v4.37.0-rc1`. The submission project path is
`gorecki2011.2-fixed-speciation-flow/lean`; the
[metadata](lean/palomar/DrMLFlow/formalization.yaml) records the review boundary.

## Independent evidence and remaining work

The [recorded checks](checks/verification.json) cover 600 tree instances, 1,376
event choices, 3,369 interval assignments, 7,206 count queries, 4,243 Hall
certificates, 4,195 residual certificates, and 1,976 exact objective comparisons,
plus the hard fixture. The source's seven-triple example is reproduced exactly.
The reference enumeration directly tests opposite daughter-branch routing and
does not use the interval relaxation.

The unresolved part is the unrestricted event-choice search and practical large
instance performance. Arbitrary non-log-concave count laws retain the exact
feasibility characterization, but the marginal flow optimizer need not optimize
them. This draft does not resolve their general complexity or enumerate all
optimal reconciliations with a polynomial total-output guarantee.

## Credits and license

The-Anh Vu-Le directed the research task. OpenAI Codex agents developed and
independently reviewed the mathematical argument, Lean source, and executable.
The cited source authors were not contacted. Apache-2.0, under the repository
[license](LICENSE).

## Submission package

[Submission guide](SUBMISSION.md) · [Source archive](palomar-submission.zip) · [Archive checksum](submission.sha256) · [Source manifest](manifest.sha256) · [Package review receipt](checks/package_verification.json).
