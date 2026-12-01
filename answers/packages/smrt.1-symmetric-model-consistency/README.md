# A likelihood criterion for symmetric rooted triples

Question **smrt.1** asks whether SMRT-ML is consistent beyond CFN. This package
establishes an exact finite-data result for the **equal-rates q-state fitted
model**, including JC, and describes the resulting MSC implication. **Partial. GTR-fitted
SMRT-ML remains open here.** The JC largest-count rule is prior work, explicitly
credited in the manuscript; the package supplies a uniform all-q proof with the
parameter boundaries and an observable sufficient condition made explicit.

## Result

Count the five equality patterns on three aligned sequences:

| Count | Pattern |
| --- | --- |
| `n0` | all three states equal |
| `n1` | A and B equal, C different |
| `n2` | A and C equal, B different |
| `n3` | B and C equal, A different |
| `n4` | all three states different |

If `n1 > n2`, `n1 > n3`, and `q * (n0 + n1) > n0 + n1 + n2 + n3 + n4`,
**every global clock-constrained equal-rates ML maximum has cherry AB and a
strictly resolved root**. The theorem allows zero counts, zero pendant-edge
lengths, and infinite-edge limits. A maximum exists on the compactified parameter
space. There is no claim that the numerical branch lengths are unique.

The criterion depends only on pairwise agreement frequencies. The accompanying
perturbation, finite-mixture, and spectral-certificate lemmas explain why it
applies to clocklike MSC data and to equal-rates likelihood fitted to a finite
mixture of stationary reversible generating models with the same species tree.
The probability construction, spectral diagonalization, weak law, and supertree
assembly are explicitly identified as the mathematical application outside the
Lean development.

## Deliverables

- [Draft paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Lean definitions](lean/SymmetricTriples/Defs.lean), [main theorem](lean/SymmetricTriples/Main.lean),
  and [robustness/certificate results](lean/SymmetricTriples/Robustness.lean).
- [Palomar Challenge](lean/palomar/SymmetricTriples/Challenge.lean),
  [Solution](lean/palomar/SymmetricTriples/Solution.lean),
  [Comparator configuration](lean/palomar/SymmetricTriples/comparator.json), and
  [v0.4 metadata](lean/palomar/SymmetricTriples/formalization.yaml).
- [Exact independent checks and certificate implementation](checks/verify.py),
  [results](checks/results.json), and [research/review notes](docs/RESEARCH_NOTES.md).
- [Reproducible submission archive](submission.tar.gz).

## Verification status

The pinned build passed. Sandboxed Comparator accepted all 15 original
targets with Lean and NanoDa. The enforcing audit checked 159 local
declarations for the permitted standard dependencies. Fifteen independent
Challenge/Solution signatures and all copied definitions match exactly.

The Python checks use exact rational arithmetic and the actual hidden-state
Markov sum. They pass:

- 16,443 hidden-state probability identities and 126 normalization/pair-marginal checks.
- 936 certified count vectors and 18,720 resolved-topology comparisons.
- 3,744 explicit star-improvement witnesses and 8,424 zero-edge boundary checks.

Finite checks support the formulas and proof directions; the uniform claims are
the stated mathematical proofs. The finite hidden-state sum is not separately
encoded in Lean. Every numbered new paper statement has an explicit matching
Lean declaration in the manuscript's correspondence table.

## Reproduce

```sh
python3 checks/verify.py
python3 lean/scripts/sync_submission.py --check
python3 checks/make_submission.py --check
```

To rebuild the PDF, run `pdflatex -halt-on-error paper.tex` twice in `docs/`.
Reproduce the pinned build and target dependency audit from `lean/`.

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
```

The canonical project path is `drafts/smrt.1-symmetric-model-consistency/lean`.
The sandboxed verification used independently exported Challenge and Solution
modules with the shipped configuration. NanoDa was available with the pinned
toolchain’s `bin` directory first on `PATH`.
The toolchain and dependency manifest are pinned to the reference package's
Lean/Mathlib revision. `python3 checks/make_submission.py` recreates the
deterministic archive without caches or transient TeX files.

## Credits

The-Anh Vu-Le directed the work. OpenAI Codex developed the all-q formulation,
wrote the manuscript, Lean draft and checks, and reviewed the statement
correspondence. Prior JC topology results remain attributed to their authors.
No independent human review or source-author endorsement is claimed.

Apache-2.0, following the repository license.
