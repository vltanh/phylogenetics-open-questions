# Exact linked-site parsimony with arbitrary mutation costs

**Verification update (2026-12-01): Partial scope preserved.** The pinned build and all 16 original targets pass. Con-ron, NanoDa and Lean accept the solution; the enforcing whole-library audit checks 456 public/private declarations using only the standard three axioms. See [the current audit](docs/AUDIT.md). The original manuscript/PDF are retained unchanged; their source-creation verification wording is historical.


**Question:** [`althaus2008.3`](../../questions.tsv), advancing `althaus2008.1`.
**Status:** Partial research result; original Lean targets compiled and kernel-checked.

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) ·
[Reference implementation](checks/linked_parsimony.py) ·
[Lean](lean/LinkedParsimony/Main.lean) · [Research log](RESEARCH_LOG.md)

## Result and scope

For the Althaus-Naujoks objective, the program jointly optimizes ancestral
sequences and parental-origin histories on any fixed binary network with any
number of reticulations. Directed mutation matrices and coordinate-specific
switching penalties are allowed. On `N` vertices, `r` reticulations, `q` states
and `L` sites, the fixed-network arithmetic bound is

`O(L * 2^r * (N*q^2 + r))`.

The `r*2^r` switching step uses materialized coordinate updates and stores
attaining predecessor indices. This is an application of classical separable
minimum transforms; no novelty claim is made for the underlying generic
algorithm. The Lean `transform` is its denotational specification, and
`transformWork` proves the separate table-circuit recurrence, not execution
cost of that denotational function.

The package also supplies a complete literal topology enumeration on
`2*n + 2*r - 1` vertices and an exact global reconstruction routine. It retains
all original vertices and directed arcs, so it does not rely on a false
weighted extension of unit-cost suppression or rerooting. Enumeration is
exponential; scalability beyond the source's optimized implementation has
not been demonstrated. Its counts are ordered encodings, not isomorphism
classes.

There are two explicit cost semantics:

- `reconstruct` optimizes direct mutation costs on reduced binary topologies.
- `reconstruct_subdivisions` optimizes direct costs on arbitrary unary
  subdivisions of those skeletons. It uses shortest-path completion and
  returns a literal expanded history with the original matrix. A simple
  state path has at most `q-1` edges, so at most `q-2` unary vertices per
  skeleton arc are needed when `q >= 2`. An unselected incoming reticulation
  arc has a constant-state unary prefix, which costs zero; only its final
  arc is unselected.

The latter equivalence requires a nonnegative, zero-diagonal common mutation
matrix. The fixed-network direct-cost scorer allows more general site- and
arc-specific rational matrices. The ordinary directed triangle inequality
exactly characterizes when all direct edges dominate their subdivisions.
Without it, replacing a direct matrix by its completion changes the declared
model.

The original authors' Hamming-specific efficient pruning rules have not been
generalized. The implementation instead uses the valid independent-column
lower bound. The catalogue question remains partial for this reason and
because graph and implementation boundaries remain outside the Lean proof.

## Example

For the two four-taxon binary columns `0011` and `0101`, unit mutation costs
and switching penalty `1/4`, global one-reticulation search returns **9/4**
with one parental switch. The optimal tree score is **3**. Search examines
462 ordered network encodings and prunes 290 using the lower-bound criterion
from Corollary 6. The output includes every ancestral state and the actual
switching history.

```sh
python3 checks/linked_parsimony.py
python3 checks/verify.py
python3 lean/scripts/sync_palomar.py --check
```

## Formalization

The Lean draft proves the paper's numbered results, including concrete
recursive tree-message correctness and witness reconstruction, column
elimination, dense/coordinate transform equality, forward-history
optimality and witnesses, safe pruning, predecessor-chain termination,
the degree-balance arithmetic, subdivision/triangle equivalence and finite
cycle removal. Every numbered result has a declaration map in the paper.

Raw graph serialization to recursive trees, degree incidence counting,
completeness of the literal topology generator, the graph-wide subdivision
lifting argument, Python extraction and runtime analyses remain explicit
paper/implementation boundaries. They are not assumed as Lean axioms or
disguised as hypotheses that already assert the desired global result.

The independent Challenge imports only Mathlib and copies the definitions.
The Solution is also self-contained: it copies the same definitions and
complete library proofs into the Challenge namespace. This is necessary
because independently declared inductive tree types are not definitionally
equal to their library counterparts. The synchronization script checks
these copies. Only Challenge targets contain intentional placeholders.

## Verification completed

Exact rational checks passed:

| Check | Count |
| --- | ---: |
| Materialized transforms compared with dense products | 200 |
| Literal exhaustive vertex-labelling emission comparisons | 540 |
| Complete switching-history optimum comparisons | 76 |
| Literal small ordered network encodings | 76 |
| Safe-pruning decisions | 152 |
| Independent adjacency-subset enumeration comparisons | 4 |
| Completion entries compared with all simple state paths | 1,100 |
| Literal expanded histories, including inactive reticulation prefixes | 880 |

Two complete global-search examples were also checked. The source audit
synchronizes 16 independent targets and 32 library declarations, with no
admissions or custom axioms in proof-bearing sources. Metadata validates
against the official v0.4 schema. All seven PDF pages were rendered and
visually inspected.

The full pinned build, all 16 original targets, enforcing complete-library audit and con-ron/NanoDa/Lean checks passed. The portable configuration runs both independent kernels. Finite tests supplement the universal proofs; human peer review and external Palomar submission remain unperformed.

## Palomar package

Project path: `althaus2008.3-linked-parsimony/lean`.

Files: [Challenge](lean/palomar/LinkedParsimony/Challenge.lean),
[Solution](lean/palomar/LinkedParsimony/Solution.lean),
[Comparator configuration](lean/palomar/LinkedParsimony/comparator.json),
[Metadata](lean/palomar/LinkedParsimony/formalization.yaml).

Lean and Mathlib are pinned at `v4.37.0-rc1`; the lockfile pins the actual
dependencies. To execute the omitted checks in an appropriate environment:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/LinkedParsimony/comparator.json
```

The source files are prepared for submission, not registered or accepted.
The manuscript explains the formal boundaries and the inherited classical
algorithms. See [SUBMISSION.md](SUBMISSION.md) for the package manifest.

## Primary sources

- Althaus and Naujoks (2008),
  [Reconstructing Phylogenetic Networks with One Recombination](https://doi.org/10.1007/978-3-540-68552-4_21).
- Naujoks (2008), [dissertation, Section 1.9](https://d-nb.info/1051324181/34).
- Kannan and Wheeler (2014),
  [general-cost network parsimony](https://doi.org/10.1089/cmb.2013.0134).
- Felzenszwalb and Huttenlocher (2012),
  [separable minimum transforms](https://doi.org/10.4086/toc.2012.v008a019).

AI-assisted draft prepared with GPT-6 Astra Pro / OpenAI Codex. Source authors
have not been contacted; no endorsement or publication-priority claim is made.
