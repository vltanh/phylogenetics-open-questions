# Joint GTR consistency from gapped alignments

**Catalogue status: Partial. Scoped results: Claimed.** Question
[`truszkowski2015.1`](https://github.com/vltanh/phylogenetics-open-questions/blob/f1b72f26a0a0763302ac7caf90e0f060fc6fd719/questions.tsv), posed by Truszkowski and Goldman
(2016), asks for consistency when a general time-reversible substitution
model is estimated jointly with the tree.

The draft proves a finite-sample likelihood certificate and **consistency in
probability** in a metric that identifies the unknown stationary composition,
normalized common reversible generator, and reduced unrooted tree. The
original almost-sure claim under only diverging pair coverage remains open
here. Proof scripts are source-reviewed and **uncompiled**.

## Result

Condition on the true indel genealogy. Let `k_S` count columns observed on
exactly taxon set `S`, let `K` be a lower bound on every taxon pair's observed
column count, and write

`D = sum over observed S of (q^|S| − 1)`.

For any positive-model candidate whose total log-likelihood is at least the
true model's score minus `η ≥ 0`,

`P(max_pair ||P_pair(candidate) − P_pair(true)||₁ > ε | genealogy)`
`≤ min(1, (16D + 8η)/(K ε²))`.

The theorem holds simultaneously for every pair, without multiplying the
bound by the number of pairs. It permits different gap categories to have
arbitrarily unbalanced sizes. Therefore `K → ∞` and `η/K → 0` suffice for
consistency in probability for every fixed finite taxon set.

The proof controls every category's possible likelihood gain through one
saturated-likelihood regret. The category bound is derived from literal iid
sample arrays and exact multinomial variance, rather than assumed as a
statistical black box. Different categories need not be independent.

An elementary orthogonal-basis argument proves that one stationary GTR pair
law at positive distance identifies the composition, normalized generator,
and that distance. It allows repeated eigenvalues and unrelated eigenbases.
Classical additive-tree uniqueness then identifies the reduced unrooted tree
from all pair distances.

## Assumptions and limits

- The alignment is the true homology alignment, with finite observed columns.
- Root and inserted letters are iid from a common stationary composition;
  substitutions across sites are independent and independent of the indel genealogy.
- A common unknown irreducible reversible generator applies across edges and
  sites, normalized to mean substitution rate one.
- Candidate pattern probabilities are positive. Approximate maximizers of
  the open positive-model likelihood are covered, including unattained suprema.
- Long indels are allowed only when these model assumptions hold. Duplication,
  substitution-dependent survival, estimated alignment error, rate mixtures,
  and nonstationary ancestral composition are not covered.

The bound is exponential in taxon count in the worst case. It supplies a
consistency theorem, not a practical global likelihood optimizer or an
optimal sequence-length guarantee. Reversible root placement is not identified.

## Files and verification

- [`docs/paper.tex`](docs/paper.tex): self-contained draft manuscript.
- [`lean/GTRGaps`](lean/GTRGaps): finite likelihood, actual sampling, risk and
  spectral proof-script drafts; [`COVERAGE.md`](COVERAGE.md) gives exact correspondence.
- [`lean/palomar/GTRGaps`](lean/palomar/GTRGaps): independent Mathlib-only
  Challenge, library-backed Solution and Comparator configuration for 18
  targets. All 16 shared definition commands are copied exactly.
- [`checks/verify.py`](checks/verify.py): independent literal-sample and GTR
  spectral checks. Run `python checks/verify.py` with NumPy and SciPy installed.
- [`RESEARCH.md`](RESEARCH.md): source and repository audit, novelty limits,
  and the remaining almost-sure question.

The checker passes 1,851 iid sample worlds, 55 exact variance identities,
4,096 gapped quartet worlds, 12,288 candidate certificate checks, and 96 GTR
parameter inversions. Finite probability and variance calculations use exact
rational arithmetic; logarithms and matrix inversions are numerical checks.

Lean compilation, elaboration, kernel verification, Comparator and NanoDa
were not run. No external Palomar submission or acceptance is claimed.

The pinned project uses Lean `v4.37.0-rc1` and Mathlib commit
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Check source and submission parity
with `python lean/scripts/sync_submission.py --check`; this checks literal
definitions and theorem headers, without invoking Lean.

## Attribution

Truszkowski and Goldman introduced the gapped consistency question and left
the joint GTR extension explicitly open. Chang's nongapped Markov-model
identifiability and consistency, standard information inequalities,
multinomial moments, the real spectral theorem, and additive-tree uniqueness
are credited in the paper. The proposed contribution is their precise
combination through the simultaneous gap-coverage certificate. Targeted
searches found no prior exact result; specialist priority review remains pending.

The-Anh Vu-Le directed the research. OpenAI Codex drafted the argument,
formal proof scripts, manuscript and checks. No independent human review is claimed.

## Prepared submission

The complete manuscript is available as [`docs/paper.pdf`](docs/paper.pdf).
[`PALOMAR.md`](PALOMAR.md) names the project path, independent Challenge, supplied
Solution, Comparator configuration, metadata and remaining formal validation commands.
[`submission.zip`](submission.zip) contains the complete prepared package;
[`MANIFEST.json`](MANIFEST.json) and [`submission.sha256`](submission.sha256) record
its contents and checksum. No external submission was made.

The coordinating review validated metadata against the included official v0.4 schema,
checked exact target-header parity and archive contents, and visually reviewed every
page of the rendered paper. This does not change the uncompiled status of the Lean draft.
