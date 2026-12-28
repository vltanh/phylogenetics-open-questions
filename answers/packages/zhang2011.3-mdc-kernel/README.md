# Minimum deep coalescence with complete genes and incomplete taxon coverage

**Partial answer to `zhang2011.3`.** For complete singly labelled rooted binary genes, minimum deep coalescence with score budget $k$ has a kernel with at most $3k$ taxa and $k$ genes. For induced-subtree scoring on incomplete genes, let $d_h$ be the number of missing taxa in the $h$th largest gene. Exact decision, witness recovery and counting optima on feasible instances take $O(2^{2d_h+6\lfloor k/h\rfloor}\operatorname{poly}(L))$ time for input length $L$.

The positive results require rooted binary genes with no repeated taxon per tree. The coverage parameter permits an incomplete profile with a nearly complete gene. General incomplete profiles inherit the published MINRTI hardness under induced-subtree scoring.

## Complete profiles

For arbitrary numbers of taxa and loci, with complete singly labelled rooted binary inputs and total extra-lineage budget `k`, this package supplies:

- A polynomial-time decision kernel with at most **`3k` taxa and `k` gene trees**, hence `O(k²)` tree vertices.
- The lower bound `strict-consensus refinement deficit ≤ every candidate's total DC score`.
- A complete polynomial input-topology scan when there are more than `k` loci.
- Exact optimum preservation and explicit lifting through consensus factors and a fixed common skeleton.
- An exact subset dynamic program, one original optimal topology, and the exact number of optimal topologies. Parameter dependence is `O(k³ 2^k + 3^k)` arithmetic operations after polynomial preprocessing.
- A sharp retained-factor family: `q = OPT = p`, `3p` retained taxa and `2^p` optimal topologies for arbitrary `p`.

The strict-consensus decomposition is due to Lin, Burleigh and Eulenstein.

## Incomplete profiles

A feasible species tree has a low-cost restriction to at least one well-covered gene. Within that gene, the smallest clade enclosing a projected species clade has few proper subclades that meet both sides of the projection. Enumerating the mixed subclades bounds the search. The dynamic program scores only joins with observations on both sides. A single complete gene suffices for fixed-parameter tractability in the score alone, even with arbitrary coverage elsewhere.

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
python checks/mdc_kernel.py checks/example.json --incomplete
```

The JSON profile uses a `genes` list of leaf strings or binary arrays. The default solver expects complete coverage and returns an optimum, its multiplicity and the consensus-factor sizes. `--kernel` takes an integer `budget` for the complete profile. `--incomplete` takes a `budget` and an optional positive `anchors` count, with the species labels given by the union of the input labels. It returns infeasibility or an optimum, its score and the number of optimal topologies. Repeated loci are allowed.

## Verification

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. Lean covers complete-input budget and graft inequalities, Bellman certificates, tree restriction, the mixed-clade bound, averaging and the exact induced-score join. Candidate enumeration, its complexity, the published consensus decomposition and program correctness use manuscript arguments or external results.

The independent tests restrict complete candidate species trees explicitly, then compare the solver with exhaustive minimization of LCA path costs.

## Submission archive and selection record

- [Submission archive](submission.zip), [payload manifest](submission-manifest.json), and [archive checksum](submission.zip.sha256).
- [Selection and priority](docs/SELECTION.md), including repository exclusions and literature answers.
- [Handoff instructions](SUBMISSION.md). Rebuild or verify the archive with `python checks/package_submission.py` or `python checks/package_submission.py --check`.
