# Linked coalescent terraces via path-incidence cones

**Question:** `sanderson2020.1` · **Overall status:** Partial · **Draft date:** 29 November 2026

This package characterizes equality of attainable rooted MSC gene-topology law families when positive internal species-tree lengths are shared across loci. It gives a finite cone certificate, an explicit positive-parameter transport, and a complete classification for common-anchor-pair coverage.

The original model-based terrace question has prior work: Habib et al. (2024) explicitly discuss pseudo-likelihood among additive scores. This package does **not** claim the first existential extension. The new target is exact equality after retaining the constraints imposed by one shared length vector. A four-taxon example shows why identical restricted topologies alone do not settle that target.

## Main result

For a candidate tree, each observed triple has a displayed topology label and a binary matrix row recording its actual internal path. Thus observed lengths are `t = A * length`. For two candidates with resolved observed triples:

\[
\mathcal F(\sigma,A)=\mathcal F(\tau,B)
\quad\Longleftrightarrow\quad
\sigma=\tau\ \text{and}\ \operatorname{cone}(A)=\operatorname{cone}(B).
\]

Equivalently, there are nonnegative matrices `C,D` satisfying `A = B*C` and `B = A*D`. For any strictly positive source vector `x`, set

\[
r=D\mathbf1,\quad
\epsilon=\frac1{1+\sum_j r_j/x_j},\quad
y=C(x-\epsilon r)+\epsilon\mathbf1.
\]

Then `y` is strictly positive and `B*y = A*x`, including invisible or duplicate columns. The necessity proof treats the positive-domain boundary explicitly using a compact coefficient box; it does not assume that nonnegative feasibility automatically preserves positivity.

Equal law families give equal likelihood value sets, profile suprema, and attainment behavior for every count table. The converse from profile equality is not claimed. The full per-locus rooted-topology extension uses the explicitly stated standard MSC sampling-consistency/restricted-metric interface in the paper.

For triples sharing an anchor pair, the exact classes are the ordered groups of outgroups along the anchor ancestry. Different classes have disjoint positive observation families. In a four-taxon example, every balanced-tree setting has likelihood at most `1/64`, while one positive caterpillar setting has likelihood `25/1296`; their profile suprema therefore differ despite identical observed rooted topologies.

## Deliverables

| File or directory | Purpose |
|---|---|
| `docs/paper.tex`, `docs/paper.pdf` | Research paper with complete proofs and explicit prior-work boundary |
| `lean/LinkedTerraces/` | Modular source proof draft: 71 theorem targets |
| `lean/palomar/LinkedTerraces/Challenge.lean` | Independent Mathlib-only challenge with intentional theorem placeholders |
| `lean/palomar/LinkedTerraces/Solution.lean` | Independent Mathlib-only solution, with no proof admissions or new axioms |
| `lean/palomar/LinkedTerraces/formalization.yaml` | Official v0.4 metadata and target-by-target alignment |
| `lean/palomar/LinkedTerraces/comparator.json` | Comparator/NanoDa configuration and axiom allowlist |
| `lean/scripts/Audit.lean` | Enforces the axiom allowlist for library declarations and selected solution targets |
| `checks/certificate.py` | Exact rational small-instance terrace certificate and positive transport |
| `checks/verify.py`, `checks/verification.json` | Independent finite checks and recorded results |
| `SUBMISSION.md` | Palomar handoff, remaining verification steps, and exact pin |
| `docs/SOURCES.md`, `docs/REVIEW.md` | Prior-art screen, source-review record, and limits |
| `submission.zip`, `SHA256SUMS` | Reproducible standalone package and content hashes |

The complete proof draft is **source-reviewed and uncompiled**. It has not passed Lean's kernel, the audit runtime, Comparator, or NanoDa and has not been submitted to Palomar. The requested reference author/maintainer convention is retained; the AI-assisted provenance is recorded in metadata.

## Paper/source correspondence

| Paper result | Principal declarations |
|---|---|
| Lemma 1: actual tree/path bridge | `exists_mrca`, `separates_iff_path`, `tree_path_incidence`, `resolved_row_visible` |
| Theorem 2: positive images, cones, certificates | `positive_transport`, `positive_inclusion_columns`, `positive_images_iff_certificate`, `positive_images_iff_cones` |
| Theorem 3: linked probability-family criterion | `msc_law_injective`, `probability_families_iff`, `probability_families_iff_certificate` |
| Corollary 4: likelihood/profile/attainment | `likelihood_bounds`, `likelihood_values_equal`, `profiles_equal`, `likelihood_attainment_equal` |
| Corollary 5: richer rooted-locus laws | `richer_law_families_iff`, with the common encoder and triple-marginal interface explicitly constructed from cited MSC background |
| Theorem 6: ordered-block classification | `column_is_principal`, `principal_is_column`, `nested_images_iff_order`, `nested_images_equal_or_disjoint`, `anchor_incidence_nested`, `anchor_families_iff_order` |
| Theorem 7: strict finite-data separation | `balanced_fixture_bound`, `ordered_fixture_likelihood`, `four_taxon_score_separation`, `four_taxon_profile_separation` |

## Executed exact checks

- All rooted binary trees on 3–6 taxa: **3, 15, 105, 945** trees, with **20,013** independent LCA-path/clade-incidence comparisons.
- All **15** nonempty four-taxon covers and **1,800** unordered candidate pairs including diagonals.
- **5,691** compatible anchor-tree pairs; the 2-, 3-, and 4-outgroup covers have **3, 13, 75** ordered-block classes.
- **600** successful exact cone certificates and positive transports across the two pair screens; an additional duplicate/invisible-column case.
- Five-taxon nontrivial terrace, exact polynomial coefficient verification of the finite-data bound, and the rational strict score gap.
- **Five** invalid-input rejections.
- Literal synchronization of all **71** Challenge/Solution/library target headers and shared definitions, solution-admission scan, and official-schema metadata validation.

## Reproduce without compiling Lean

Run from this question directory:

```sh
python -B checks/verify.py
python -B checks/certificate.py checks/example.json
python -B lean/scripts/sync_submission.py --check
python -B checks/check_metadata.py
python -B checks/package.py
```

The mathematical checker and certificate implementation use Python's standard library and exact integer/rational arithmetic. Only the metadata validator needs the packages pinned in `checks/requirements.txt`.

The reference certificate search enumerates independent column supports, so its worst-case running time is exponential. Large instances should use rational linear programming with exact post-verification of `C,D`; no floating-point feasibility decision is accepted by the supplied checker. This interface rejects empty covers/matrices, although the abstract finite-dimensional theorem handles empty index sets.

Lean is pinned to `leanprover/lean4:v4.37.0-rc1`; Mathlib to `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The complete dependency lock is included. See `SUBMISSION.md` for the unexecuted compilation and Palomar verification commands.

## Scope and remaining work

The exact core covers rooted three-taxon loci or the corresponding composite likelihood, with free positive internal coalescent lengths linked across loci. The richer-law corollary uses standard MSC sampling consistency and identification of each restricted internal metric from its triple marginals; the Lean transfer proves the encoder algebra, not a newly implemented stochastic MSC process.

Unrooted gene observations, sequence likelihoods, uncertain gene trees, locus-specific population scaling, Bayesian integration, zero-length boundary classification, the converse from all finite-data profiles, and empirical search performance remain outside this result. The finite examples do not substitute for the general mathematical proof.
