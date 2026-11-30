# Research record and source audit

Audit date: 29 November 2026 (America/Chicago). Parent baseline:
`0960bcc7ac47dc7e28b8be676aaefecac5665507`.

## Selection

The initially assigned long-standing question, `maddison1995.1`, had already been
approached in commit `1ab6305`, branch
`research/ancestral-maddison-20261129`, PR #127. It was immediately excluded.
`zhang2010.1` likewise had PR #141, and `moutet2025.2` had PR #145. No package or
all-state PR for `moutet2025.1` was found in the audited fetched refs, histories,
and question-specific PR queries. The broader selection record, including
published resolutions of older candidate questions, is in `selection-audit.md`.

The selected 2025 question is newer, but has an explicit implementable target
and does not overlap the affine-cost result. The authors already suggest that
the optimization is possible. This package completes that proposed algorithm
rather than claiming a surprising structural discovery.

## Primary sources consulted

1. Moutet, Rivals and Pardi (2025), *Algorithms to reconstruct past indels:
   The deletion-only parsimony problem*,
   https://doi.org/10.1371/journal.pcbi.1012585.
   Full article XML and printable PDF were read. The question is Section 6,
   page 15. Definitions 4 and 6 specify the actual event cost and DPP model;
   Section 3 supplies gap Rules R1/R2, Section 5 graph Rules R3, and Theorems
   1/2/4 give correctness and the original O(nm) bound.
2. The paper's full supplement,
   https://doi.org/10.1371/journal.pcbi.1012585.s001.
   Lemma 9 defines b as distinct whole-column changes and identifies b+1 blocks.
   Lemmas 10--11 prove breakpoint inheritance, including during the top-down pass.
   These facts are published background. Section 3.2 proves graph planarity and
   linear construction. The supplement was downloaded and read directly.
3. The authors' preprint record,
   https://doi.org/10.1101/2024.10.24.620030, and publication page,
   https://www.lirmm.fr/~rivals/publication/.
4. The article links code at https://gite.lirmm.fr/rivals/asr_indel.
   Search-indexed documentation describes the published deletion-only
   feasibility experiment. A reliable full live source checkout was not
   obtained, so this audit does not certify the current state of that external
   repository.

Literature queries included the exact article title, the authors with
"deletion-only" and "boundaries", "deletion-only" with "compressed", the
O(nb) target, and Moutet/parsimony/2026. Stronger primary-source searches were
used after the initial routine search. No later published resolution of this
specific graph-compression request was located. This is a bounded documented
search, not a guarantee that no unpublished or unindexed implementation exists.

## Main decisions and resolved risks

- **Parameter check:** b is not total gaps. It is the number of distinct adjacent
  unequal whole columns, including the sentinel transitions. Keeping sentinels
  separately gives internal width q <= b+1.
- **All optima, not one canonical optimum:** repeated columns might superficially
  appear to permit partially retained ancestral blocks. Published whole-gap
  optimality rules exclude this. The Lean local-rule argument derives the
  exclusion by induction and does not assume the conclusion.
- **Physical deletion cost:** parent-absent positions are skipped and cannot
  split a deletion. The formal scan and both independent brute-force oracles
  implement this objective, not raw aligned zero-run counts.
- **Graph cost:** copying parent arcs once avoids an accidental O(b squared)
  per-node implementation. The core uses a tail-indexed copy-limit array and
  deterministic duplicate suppression.
- **Input lower bound:** a raw matrix still needs O(nm) reading. The faster bound
  applies to the source's sorted gap-form input. Empty and zero-boundary inputs
  justify O(n(b+1)), with O(nb) for b > 0.
- **Output semantics:** graph paths describe marginal node rows. Uniform distinct
  node rows are not a posterior and are not uniform whole-tree histories.

## Scope and further work

The complete question-specific mathematical claim is the exact compressed graph
algorithm for binary, unit-cost DPP inputs. The whole-optimum bijection is the
stronger structural statement that supports it. Original MRP correctness is
cited and is a visible premise in the Lean transfer theorem. Runtime analysis
and Python refinement remain handwritten; no formal verification of those
interfaces is implied by source synchronization.

No attempt was made to reopen `moutet2025.2` or to relabel a generic graph
dynamic program as a new ancestral-posterior result. Optional support queries
are standard consequences. Remaining implementation work includes empirical
benchmarking and formal kernel replay; those do not change the stated new
question-specific algorithmic claim.
