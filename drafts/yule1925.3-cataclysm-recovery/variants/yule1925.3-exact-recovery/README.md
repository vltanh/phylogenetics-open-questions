# Exact recovery of genus-size distributions after Yule's cataclysm

**Question:** `yule1925.3` (1925, Section IV, p. 60).
**Status: Claimed (mathematical answer); draft Lean, not kernel checked.**
The original finite-age per-genus model and arbitrary initial positive size distribution are covered; this is not a claim of publication priority. The adjacent `yule1925.2` goodness-of-fit question is not claimed.

- [Manuscript](docs/paper.tex): exact normalized expected frequency after a pulse, explicit mixture, repeated pulses, exponential forgetting.
- [Lean definitions](lean/YuleRecovery/Defs.lean), [proofs](lean/YuleRecovery/Main.lean).
- [Palomar challenge](lean/palomar/YuleRecovery/Challenge.lean), [solution](lean/palomar/YuleRecovery/Solution.lean), [comparator](lean/palomar/YuleRecovery/comparator.json), [metadata](lean/palomar/YuleRecovery/formalization.yaml).
- [Independent exact-rational checks](checks/verify.py).

The proof is complete at the mathematical PGF/cohort-frequency level. The Lean source has been manually reviewed for the algebraic identities, equality of the two PGF representations and event bound, but has not been elaborated. The biological stochastic setup and passage from event-wise bound to TV are text, not formalized. The challenge intentionally has placeholders; the solution/library do not. No claim of kernel verification, successful comparator, or accepted submission.

## Literature and repository audit

Inspected the live main questions.tsv, PR map and all-state PR search for yule1925 (no matches); selected the century-old explicit question with no listed draft. Read Yule pp. 59–60 and related finite-age distribution. Reed & Hughes (2007, DOI 10.1186/1742-4682-4-12) derive founder/derived size laws under a different per-species generic-mutation model. The 2025 centenary articles PMID 39976410 and 39976403 give much more general branching/extinction context. Standard PGF operations are prior knowledge; the specialization is an explicit solution, not an assertion of previously unknown theory.

## Reproduction

```sh
python3 checks/verify.py
cd docs && pdflatex paper.tex && pdflatex paper.tex && cd ..
cd lean
lake update
lake build
```

For Palomar use the challenge/solution pair and comparator.json with the pinned toolchain. Build, comparator replay and metadata validation remain to be performed. This is submission-layout source, not a verified submission archive.
