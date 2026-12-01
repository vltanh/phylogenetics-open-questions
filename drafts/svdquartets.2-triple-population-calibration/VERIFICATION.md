# Current verification (2026-12-01)

Catalogue status remains **Partial**. Pinned build, all 19 original targets, enforcing whole audit (121 public/private declarations), con-ron (40,410 verified exported declarations), NanoDa and Lean passed. See [docs/AUDIT.md](docs/AUDIT.md) and `checks/integration-evidence`. The original manuscript/PDF remain unchanged.

The source-creation record below is retained as historical provenance; its uncompiled/not-run wording predates this repair. No external submission or human review is claimed.

---

# Verification record

Status: manually/source reviewed, **not Lean compiled or kernel verified**.
The generic statements range over all admissible real parameters and arbitrary
index sets; the finite checks below supplement the arguments.

## Performed

- Derived the JC contrast formulas from the ordinary four-state pruning model.
- Independently derived early/late coalescent integrals and checked the
  cancellation, mutation/time units, strict/non-strict image boundaries,
  inverse uniqueness, full symmetric law reconstruction, and channel scope.
- Compared the formulas with the authors' 2024 three-taxon source, while
  crediting earlier qAge joint estimation.
- Checked Mathlib API names against pinned source commit
  `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` (v4.37.0-rc1).
- Exact independent checks (`checks/results.json`): 5,313 rational
  image/inverse cases; 1,280 individual-pattern comparisons after ordinary
  pruning plus explicit coalescent integration; 128 conditioned channel
  contrast identities; 16 deterministic error-box corners; four infeasible
  regressions.
- Exact source synchronization for all 19 independent Challenge/Solution
  targets and the copied definitions. No proof holes or added axioms in the
  library/Solution source; the Challenge contains its 19 intended placeholders.
- A separate coordinating agent reviewed the integral cancellation and
  image/inverse argument, mutation scaling, and observed-law boundaries.
- A second research agent independently reviewed the early/late integrals,
  complete moment image, inverse, pattern table, units, terminal JC invariance,
  and relevant Mathlib integral/division APIs. No material mathematical defect
  was identified; elaboration remains unchecked.
- Validated `formalization.yaml` against the Palomar v0.4 metadata schema.
- Built the six-page PDF from LaTeX with resolved references and no overfull
  boxes. Rendered and visually inspected every final page. The abstract and
  implementation notes explicitly retain the nonzero-fidelity restriction on
  terminal channels.
- Built a deterministic standalone submission archive, checked its member
  bytes and SHA-256 manifest, and verified that its packaging script works
  after extraction without access to the parent repository.

The static synchronization test checks literal statements and definitions.
It does not establish elaboration, definitional equality in a kernel, or
transitive axiom use.

## Formal scope

Every numbered new result of the manuscript has explicit proof-script drafts
and a correspondence table. The proof follows the same finite JC contraction,
exponential integration, positive-denominator algebra, square-root inversion,
and logarithmic recovery used in the paper.

The Lean integrals implement the pair/triple histories after ordinary JC
contrast contraction. MSC sampling consistency, arbitrary-taxon random-tree
construction, and the standard symmetry of that process are cited background.
The all-pairs theorem is an unrestricted scalar array identity; its phylogenetic
application concerns distinct sampled taxa and a supplied rooted tree.
No stochastic asymptotic theorem, performance improvement, or general GTR
result is hidden in these targets.

## Not performed

- Lean elaboration/compilation, runtime axiom audits, Comparator, or NanoDa.
- Human expert review or exhaustive novelty certification.
- External Palomar registration, submission, or acceptance.

The package is prepared for source review and later Palomar verification.
