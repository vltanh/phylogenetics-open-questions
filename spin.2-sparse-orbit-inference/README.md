# Sparse exact inference for SPIn symmetries

**Status: Partial — `spin.2`.** The package provides an executable extension of
SPIn's linear orbit-symmetry tests to arbitrary taxon counts. It does not settle
power, missing-data handling, or general evolutionary-model selection.

The implementation stores observed nucleotide patterns and their at-most-24-member
orbits. It supports JC, K80, K81 and SSM, has no 21-taxon limit, and supplies:

- An exact rational sequential evidence process with a finite first-crossing bound.
- A closed factorial formula agreeing with the sequential updates.
- An iid conditional Monte Carlo likelihood-ratio test with exact integer ordering.
- A 64-taxon FASTA example and independent exact checks.

The accompanying characterization shows that every proper population taxon
marginal can be uniform even when the full positive distribution is at exact
total-variation distance `eta/2` from every listed symmetry class. The sequential
procedure also has a precise sparse-data limit: evidence stays at 1 while all
observed orbits are distinct.

## Mathematical and practical scope

The tested object is the **linear orbit-symmetry class intersected with the
probability simplex**. A phylogenetic model implying those equalities is covered,
but nonrejection does not certify a stochastic mixture representation, a topology,
branch lengths, or the number of mixture components.

The sequential test allows arbitrary history-dependent orbit masses provided the
next orientation is conditionally uniform. The Monte Carlo test assumes iid sites;
conditioning on future orbit labels is not justified under arbitrary adaptive
orbit masses. Four simultaneous model tests require a joint error budget, such as
`--alpha 0.0125` for each to control total error at 0.05.

Dirichlet-mixture evidence, conditional randomization and group-invariance testing
are established methods, credited in the [paper](docs/paper.pdf) and
[research record](RESEARCH_RECORD.md). This contribution specializes them to the
SPIn problem and packages the explicit finite guarantees and obstruction. It does
not claim new general statistical theory or an empirically superior selector.

## Run

```sh
python src/spin_sparse.py checks/example_64_taxa.fasta --model all --draws 999 --seed 17
python checks/verify.py
python checks/independent_ssm.py
python checks/sync_targets.py --check
```

The CLI's rejection decisions use exact rational evidence and a rational alpha
threshold. Logarithms are approximate diagnostics. The Monte Carlo p-value uses
integer comparisons of `product(count ** count)`, including ties. This is a random
p-value with exact type-I validity under its null, not exact numerical tail
enumeration. Empty alignments, gaps and ambiguous symbols are rejected.

Canonicalization uses `O(24*n*U)` character operations for `U` observed patterns,
and `B` resamples use `O(B*L)` orientation samples for `L` sites. Exact integer and
rational bit costs also grow with alignment length. There is no exponential
pattern table, but useful statistical power is not guaranteed for arbitrary `n`.

## Proof and verification status

[The manuscript](docs/paper.tex) has seven numbered results and
[17 independent Palomar targets](docs/theorem-map.json). The finite probability
laws are explicit products of `q(history,orbit)/orbit_size`, with history, count
updates and first-crossing recursion. The marginal counterexample uses actual
four-letter words and finite total variation.

**Lean is a mathematically reviewed, source-reviewed, uncompiled draft.** No
elaboration, kernel verification, executed transitive axiom audit, Comparator,
NanoDa or external Palomar submission is claimed. Only Challenge contains
intentional proof placeholders; the proof library and Solution contain none.
The actual model-to-group interpretation is cited background, and Python-to-Lean
implementation refinement is not formalized.

`checks/results.json` records 24,039 exact assertions on actual groups, adaptive finite
cylinders, factorial identities, stopping bounds, rank validity, marginal
identities and total-variation witnesses. The coordinating agent's separate
`checks/independent_ssm.py` exhaustively checks 5,460 SSM paths, including exact
expected wealth and a six-step first-crossing probability of `55/256` at threshold
2. The paper-to-Lean map and copied
definitions/statement signatures are checked mechanically at source level.

## Layout

- `docs/`: paper source/PDF and theorem map.
- `src/`: standard-library reference implementation.
- `lean/`: pinned Lean/Mathlib project, proof source and Palomar files.
- `checks/`: exact computations, source synchronization and package builder.
- `RESEARCH_RECORD.md`, `SELECTION_AUDIT.md`: literature, repository search and limits.
- `SUBMISSION.md`, `submission.zip`: Palomar validation handoff.

See [submission instructions](SUBMISSION.md) for the commands still to execute.

## Credits

The-Anh Vu-Le directed the research question and requested the deliverables.
OpenAI Codex agents prepared the mathematical arguments, implementation, source
drafts and manuscript, with coordinating-agent review. No human expert endorsement
or independent peer review is asserted. The repository's Apache-2.0 license is
included.
