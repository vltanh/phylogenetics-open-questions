# Verification record

Date: 2026-11-29.

## Completed

- Read the original Francis–Moulton accepted manuscript, particularly Sections
  3–7, through the public UEA manuscript.
- Checked current primary-source search results for the exact model and
  independent switching direction. No subsequent direct resolution was found
  in the targeted search; this is not an exhaustive priority certification.
- Initial repository search returned no match. A refreshed search found PR39,
  which already treats nonsingular symmetric HMM identification. The generic
  HMM extension was stopped. The subsequent contribution targets coordinate
  and rate recovery from the identified transition matrix, an explicit
  remaining boundary of that draft. PR39 is not used as a verified theorem.
- Read Alexandrovich, Holzmann and Leister, arXiv:1404.4210v2, Section 2,
  especially Theorem 1 and Corollaries 3–4. These give a primary-source external
  HMM bridge for distinct emissions and full-rank ergodic transitions.
- Reviewed the finite product identity, duality, perturbation, threshold,
  Bernoulli normalization, union bound, cumulative-XOR indexing, and uniform
  initial-support arguments.
- Checked relevant Mathlib APIs at exact commit
  `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, including `Fintype.prod_sum`,
  `Fintype.sum_prod_type`, `Finset.prod_le_prod₀`, and `Finset.abs_sum_le_sum_abs`.
- Inspected the additional pinned APIs `Fintype.prod_equiv`, `Fintype.sum_equiv`,
  `Finset.prod_lt_prod₀`, `Finset.mul_prod_erase`, and `sq_pos_of_ne_zero`.
- Reviewed the exact matrix-square calculation, coordinatewise interval proof,
  strict-product equality condition, cube-edge characterization, original-rate
  ratio, and both directions of the state-permutation characterization.
- Independently reviewed the actual fair-coordinate factor, equal-row classes,
  explicit class cardinality equivalence, quotient aggregation, and the final
  conjugacy theorem for all interior rate multisets. The latter uses an actual
  subtype-class equivalence and descended core-state bijection, not an assumed
  quotient identification result.
- Ran `python checks/verify.py`: **passed**, with 9 actual RM target checks,
  300 finite-library target checks, and 101 explicit XOR histories.
- Ran `python checks/recover.py checks/example.json`: recovered source labels
  0 and 1 and rejected ordinary-tree label 2, with exact rational bounds.
- Ran `python checks/verify_rates.py`: **passed**, 86 exact matrix-recovery cases,
  including all permutations of selected small matrices, repeated rates, rates
  above and below one half, and dimensions through five. Every triple's product
  interval identity was checked, as were the two-step kernel, coordinate bits,
  rate multiset, and exact reconstructed entries.
- Ran 25 additional exact half-rate cases, including mixed and all-fair kernels.
  Checked equal-row classes, size `2^h`, class aggregation to the non-half kernel,
  rate multiplicities, and full reconstructed entries under random state permutations.
- Verified the endpoint shear conjugacy of `(1,0)` and `(1,1)`; their rate
  multisets differ. Two endpoint examples were rejected by the certificate algorithm.
- Ran the permuted-matrix example: recovered rates `3/4` and `1/3` with an exact
  reconstructed transition matrix.
- Generated matching 24-target Challenge/Solution declaration headers using
  `lean/scripts/sync_statements.py`; the Challenge imports theorem-free `Defs`
  and `RateDefs`, plus theorem-free `HalfDefs`.

- Independent review by another research agent found no substantive mathematical
  or model-scope flaw; the singleton-library/site-count boundary was clarified.
- The complete non-half coordinate and half-rate quotient arguments received
  independent mathematical and source/API review. No substantive flaw was found.
- The final ten-page manuscript, including the half-rate extension, was built
  with pdfLaTeX and visually inspected on every page. No clipping or unresolved
  references were found. The reviewed PDF is included as `docs/paper.pdf`.
- Final metadata passed the official v0.4 schema. All 24 metadata targets,
  comparator names, and generated Challenge/Solution headers agree. Source
  checks confirmed 16 numbered paper results, 24 Challenge placeholders,
  no proof placeholders or custom axioms in the proof library/Solution, and
  no proof-library imports in the Challenge or canonical definition modules.

## Not performed

Lean compilation, kernel checking, the axiom-audit commands, and Palomar
comparison have not been run. The user requested a reviewed Lean draft without
compilation. The existence of a tactic proof in a source file is not recorded as
a successful kernel check. No `sorry`, `admit`, or custom axiom occurs in the
proof library/Solution; twenty-four Challenge placeholders are intentional.

## Actual model check

The network has arcs `r→u, r→v, u→a, v→b, u→h, v→h, h→c`.
The unique reticulation is `h`. Its two displayed trees retain all vertices and
all degree-two subdivisions. The binary mutation probability is `1/10` per arc,
with a uniform root state. For every leaf pattern, the check sums every internal
state assignment. It compares this one-reticulation network to the ordinary
rooted tree `r→a, r→u, u→b, u→c`.

The complete two-site observation law is calculated both by the HMM recursion
and by exact score summation. Zero switching and positive switching `1/100000000`
are checked. General finite-library checks cover up to three independent
reticulations, unequal switch probabilities, and repeated emission labels.

## Source caution

In the accepted manuscript's proof of Theorem 6.1, the logarithmic display after
equation (8) bounds `log(a+b)` by `log(a)+log(b)`. This is not a valid inequality
for positive probabilities. The present argument uses direct nonnegative sums
and an explicit switch budget. This identifies a proof-step issue, not a
counterexample to the source theorem.

## Reproduction boundaries

The graph-to-emission construction, published graph reconstruction theorem,
and external HMM identification theorem are not formalized. The draft's new
numbered results and Palomar targets are the finite-law and matrix statements
listed in the manuscript. The Python reference programs have not been verified
by Lean. No empirical block-law confidence interval, numerical matrix-recovery
stability guarantee, or polynomial-time whole-network algorithm is claimed.
At singular half-rate transitions the matrix-level rate theorem assumes the
matrix is supplied. The published full-rank HMM identification theorem does not
supply it, and observation-law identifiability in that regime remains open here.
