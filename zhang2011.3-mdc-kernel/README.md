# `zhang2011.3`: a total-score kernel for complete MDC

**Status: Partial.** The proposed complete-taxon result is a claimed draft theorem. The positive result covers complete singly labelled inputs. Under Zhang's induced-subtree convention, arbitrary incomplete inputs already inherit W[2]-hardness from published MINRTI results; that literature consequence is credited explicitly. **Lean is source-reviewed and uncompiled.**

For arbitrary numbers of taxa and loci, with complete singly labelled rooted binary inputs and total extra-lineage budget `k`, this package supplies:

- A polynomial-time decision kernel with at most **`3k` taxa and `k` gene trees**, hence `O(k²)` tree vertices.
- The lower bound `strict-consensus refinement deficit ≤ every candidate's total DC score`.
- A complete polynomial input-topology scan when there are more than `k` loci.
- Exact optimum preservation and explicit lifting through consensus factors and a fixed common skeleton.
- An exact subset dynamic program, one original optimal topology, and the exact number of optimal topologies. Parameter dependence is `O(k³ 2^k + 3^k)` arithmetic operations after polynomial preprocessing.
- A sharp retained-factor family: `q = OPT = p`, `3p` retained taxa and `2^p` optimal topologies for arbitrary `p`.

The published Lin–Burleigh–Eulenstein Pareto and decomposition theorems are essential background and are credited. The new result is the budget reduction and kernel consequence, not the strict-consensus decomposition itself. Publication priority remains subject to specialist review. For incomplete gene trees, Zhang defines a gene score on the induced species restriction; a rooted triplet then costs zero when displayed and one otherwise. Byrka–Guillemot–Jansson (2010), Corollary 4, therefore gives the general incomplete model a known W[2]-hardness barrier. This is a credited consequence, not a new hardness claim.

## Files

- `docs/paper.tex` and `docs/paper.pdf`: manuscript.
- `docs/COVERAGE.md`: exact paper/Lean correspondence and formal boundaries.
- `docs/RESEARCH.md`: original source, repository exclusions, literature search and priority decision.
- `checks/mdc_kernel.py`: exact kernel, solver and lift API.
- `checks/verify.py`: independent literal LCA-edge tests of the implementation.
- `lean/MdcKernel/`: actual binary-tree and multifurcating-shape proof source.
- `lean/palomar/MdcKernel/`: independent Challenge/Solution, Comparator and v0.4 metadata.
- `SUBMISSION.md`: submission review instructions; the prepared archive is not a submission.

## Reproduce

```bash
python checks/verify.py
python lean/scripts/sync_palomar.py --check
python checks/mdc_kernel.py checks/example.json
python checks/mdc_kernel.py checks/example.json --kernel
```

The input is JSON with a `genes` list. A leaf is a string and an internal node is a two-element list. `--kernel` additionally reads the integer `budget`. Repeated loci are allowed. Repeated taxa, unequal leaf sets, nonbinary nodes and negative budgets are rejected. The ordinary solver returns an original species tree, exact score, number of optima and consensus-factor sizes. `lift_kernel_solution(original_profile, reduced_tree)` lifts any reduced optimum that contains the common kernel skeleton and checks exact score preservation.

## Verification status

The supplied checker passed 11,261 independent LCA/lineage comparisons, 5,793 exhaustive/random profile optimizations, 425,538 factor lifts, 29,081 budget cases, 1,080 nested factor lifts, 135 nested profiles, 13,432 lifts of reduced solutions, and 24 members of the sharp family. These are exact checks, not a proof for untested instances.

All 46 theorem statements and 26 model definitions are synchronized between standalone Challenge/Solution files. Implementation and Solution contain no intentionally admitted proofs or added axioms. Only Challenge contains intentional specification holes. No successful Lean elaboration, compilation, kernel checking, actual axiom extraction, Comparator or NanoDa execution is claimed.

The Lean model includes literal maximal-subtree lineage counts, cardinal bounds, actual disjoint joins and Bellman inequalities. The published Pareto theorem, construction of the strict consensus, nested quotient/assembly bijections, Python refinement and running-time analysis are explicit background or implementation boundaries. The overall mathematical kernel claim must not be described as fully kernel-verified.

## Submission archive and selection record

- [Submission archive](submission.zip), [payload manifest](submission-manifest.json), and [archive checksum](submission.zip.sha256).
- [Selection and priority](docs/SELECTION.md), including repository exclusions and literature answers.
- [Handoff instructions](SUBMISSION.md). Rebuild or verify the archive with `python checks/package_submission.py` or `python checks/package_submission.py --check`.
