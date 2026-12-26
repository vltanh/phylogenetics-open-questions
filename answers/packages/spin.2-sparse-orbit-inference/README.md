# Calibrated SPIn selection for arbitrary taxon counts

**Status: Claimed — theoretical resolution of `spin.2`.** The package extends
SPIn's linear orbit-symmetry hierarchy to arbitrary taxon counts, with sampling-based
inference, explicit finite-sample calibration and power, and universal consistency
for every fixed finite iid pattern distribution. This answers the catalogue's
request for a larger-species statistical extension in SPIn's linear-model setting.
The finite Lean proofs pass the pinned build and both independent Comparator kernels. Biological
stochastic-mixture membership, missing data, realistic-data validation and sharper
power under phylogenetic restrictions remain separate directions for further work.

The implementation stores observed nucleotide patterns and their at-most-24-member
orbits. It supports JC, K80, K81 and SSM, has no 21-taxon limit, and supplies:

- An exact rational sequential evidence process with a finite first-crossing bound.
- A closed factorial formula agreeing with the sequential updates.
- An iid conditional Monte Carlo likelihood-ratio test with exact integer ordering.
- A calibrated selector of the smallest JC–K80–K81–SSM–GMM symmetry class.
- A dimension-free finite error bound, explicit separation condition, and a
  proof of universal finite-alphabet consistency.
- A 64-taxon FASTA example and independent exact checks.

**Observed-pattern sparsity is prior work:** the original SPIn paper explicitly
describes using invariants involving observed patterns. The additions here are
the calibration, exact decisions, finite power/consistency guarantees, explicit
formal drafts, and obstruction; sparsity itself is not claimed as new.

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

The separate selector assumes iid sites and has one simultaneous guarantee for
all classes, so it does not need a four-way budget split. It uses `B=2r+1`
independent blocks, each with `m` sites, and the median `D` of the integer count
differences for every required within-orbit pair. It rejects a class exactly
when some `D² > 32m`. With probability at least
`1 - choose(B,r+1)/16^(r+1)`, it never selects a class more complex than the
smallest true symmetry class. If every smaller class has a population pair gap
`Delta` satisfying **`m*Delta² > 128`**, it selects the true smallest class at
that same confidence. The bound is at most `4^(-r)/16`.

The dimension-free identity behind this guarantee is
`E ||p_hat - p||² = (1 - sum(p²))/m <= 1/m`. A single good-block event controls
all pair differences, avoiding a union bound over `4^n` patterns. Finite positive
separation and increasing block size/count give universal consistency. This is
a gap-dependent guarantee: relevant gaps can shrink rapidly with taxon count,
and no taxa-independent worst-case sample bound is asserted.

Dirichlet-mixture evidence, conditional randomization, group-invariance testing
and median-of-means amplification
are established methods, credited in the [paper](docs/paper.pdf) and
[research record](RESEARCH_RECORD.md). This contribution specializes them to the
SPIn problem and packages the explicit finite guarantees and obstruction. It
does not claim new general statistical theory or an empirically superior selector.

## Run

```sh
python src/spin_sparse.py checks/example_64_taxa.fasta --model all --draws 999 --seed 17
python src/spin_selector.py checks/example_64_taxa.fasta --alpha 0.05
python checks/verify.py
python checks/independent_ssm.py
python checks/selector_verify.py
python checks/sync_targets.py --check
```

The CLI's rejection decisions use exact rational evidence and a rational alpha
threshold. Logarithms are approximate diagnostics. The Monte Carlo p-value uses
integer comparisons of `product(count ** count)`, including ties. This is a random
p-value with exact type-I validity under its null, not exact numerical tail
enumeration. Empty alignments, gaps and ambiguous symbols are rejected.

By default the selector assigns risk `alpha/[L(L+1)]` at each inspected alignment
length `L`, chooses the smallest odd block count meeting that budget, and uses
`floor(L/B)` sites per block. The standard union-bound schedule permits inspecting
multiple prefixes or stopping adaptively under the iid assumption. Fewer than
`B` remainder sites are unused; very short inputs may produce an explicit
insufficient-sites status. `--fixed-sample` spends the full alpha at one length.
The small example may select JC because its data are insufficient to separate
classes; nonrejection is not positive biological evidence for JC.

Canonicalization uses `O(24*n*U)` character operations for `U` observed patterns,
and `B` resamples use `O(B*L)` orientation samples for `L` sites. Exact integer and
rational bit costs also grow with alignment length. There is no exponential
pattern table. The selector adds at most `choose(24,2)*K*B*log(B)` count-comparison
work for `K` observed orbits; orbits occurring in at most half the blocks are
skipped exactly because all their pair medians are zero.

## Proof and verification status

[The manuscript](docs/paper.tex) has twelve numbered results and
[31 independent Palomar targets](docs/theorem-map.json). The finite probability
laws are explicit products of `q(history,orbit)/orbit_size`, with history, count
updates and first-crossing recursion. The marginal counterexample uses actual
four-letter words and finite total variation.
Selector proofs start with the actual finite product sampling law and derive the
multinomial moment identity, majority risk, median accuracy, finite selection
error, exact integer rule, and finite consistency cutoffs. No desired probability
bound or law-of-large-numbers conclusion is assumed.

The pinned full build, all 31 original target axiom audits and both Lean and NanoDa Comparator kernels pass. The complete audit in `lean/scripts/FullAudit.lean` covers 512 library and independent Solution declarations, finding only `propext`, `Quot.sound` and `Classical.choice`. Only Challenge contains intentional proof placeholders; library and Solution contain none. External Palomar submission and specialist human review remain pending. The model-to-group interpretation, Monte Carlo exchangeability/prefix scheduling and Python refinement retain their explicit paper-level boundaries.

All 66 original theorem headers are preserved, with only the intended `n` made explicit in `totalVariation_to_uniform`. `Defs.lean`, `SelectorDefs.lean` and the comparator configuration are byte-identical to the original PR. Proof repairs make finite-product and count-sum rewrites explicit, supply finite-function/test arguments and finite-set witnesses, and use nonnegative multiplication directly in strict-inequality arguments. The independent Solution replays the same complete proofs against its literal copied definitions. Challenge retains the same module/section scopes and 35 supporting proofs, replacing only the 31 configured target proofs with intentional holes. No equality between recursive model copies or desired probability conclusion is assumed.

`checks/results.json` records 24,039 exact assertions on actual groups, adaptive finite
cylinders, factorial identities, stopping bounds, rank validity, marginal
identities and total-variation witnesses. The coordinating agent's separate
`checks/independent_ssm.py` exhaustively checks 5,460 SSM paths, including exact
expected wealth and a six-step first-crossing probability of `55/256` at threshold
2. The paper-to-Lean map and copied
definitions/statement signatures are checked mechanically at source level.
`checks/selector-results.json` adds 16,118 exact assertions, including exhaustive
finite moment/rank checks, sparse-versus-dense median agreement, and all five
hierarchy levels on balanced 64-taxon, 73,728-site examples. The latter are
deterministic correctness cases, not empirical phylogenetic benchmarks. The
standard prefix union-bound scheduling wrapper and Python refinement remain
outside the Lean probability targets.

## Layout

- `docs/`: paper source/PDF and theorem map.
- `src/`: standard-library reference implementation.
- `lean/`: pinned Lean/Mathlib project, proof source and Palomar files.
- `checks/`: exact computations, source synchronization and package builder.
- `RESEARCH_RECORD.md`, `SELECTION_AUDIT.md`: literature, repository search and limits.
- `SUBMISSION.md`, `submission.zip`: Palomar validation handoff.

See [submission instructions](SUBMISSION.md) and [verification record](docs/VERIFICATION.md) for executed checks and reproduction commands.

## Credits

The-Anh Vu-Le directed the research question and requested the deliverables.
OpenAI Codex agents prepared the mathematical arguments, implementation, source
drafts and manuscript, with coordinating-agent review. No human expert endorsement
or independent peer review is asserted. The repository's Apache-2.0 license is
included.
