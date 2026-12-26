# Exponential bad cases for Gotoh's exact profile-alignment pruning

**Result status: Partial.** See [STATUS.md](STATUS.md) for the established result, unresolved part of the original question, and decision to move on.

**Question:** `gotoh1993.1`, heuristic alignment, theoretical, 1993. The catalogue asks for bad-case performance of algorithm D after its candidate-pruning tests.

**Result:** Two diagonal one-letter profiles of size `3k × 3k`, with alphabet `{A,C}`, gap cost `length + 2`, and substitution cost `d(A,C)=5`, retain at least **`3^k` distinct comparison states** at cell `(3k,3k)`. Every distinct state survives all four of Gotoh's published extremal tests, for any tied references, repeated passes, and arbitrary candidate subsets. The result extends to rational scores `u≥0`, `0<δ<v`, and `d(A,C)=2(u+v)−δ`. The stronger Kececioglu–Starrett pairwise dominance test also removes no distinct states in this interval.

The bound is exponential in row count and profile width. The dense input has `18k²` entries, so this family gives `exp(Ω(√L))` in dense input length `L`. It proves a bad case for the explicit state-list rules, not a lower bound for every possible alignment algorithm.

## What is new and what was known

The one-letter diagonal construction and exponential **unpruned** state counts were already known. Kececioglu and Starrett (2004) analyzed unpruned shape counts and showed that their dominance pruning is stronger than Gotoh's four tests. Starrett's 2008 dissertation uses the diagonal profiles and reports empirical growth with pruning over the tested range, while leaving tighter analysis with dominance pruning open. This draft credits those results and adds the analytic no-pruning interval and uniform lower bound; it does not present the old construction as new.

Primary sources:

- Gotoh (1993), [DOI](https://doi.org/10.1093/bioinformatics/9.3.361), [full paper](https://ai.vub.ac.be/sites/default/files/CABIOS%201993%20Gotoh.pdf). Figure 1 and equations (8)–(11), pp. 362 and 365–366; question in the discussion, p. 369.
- Kececioglu and Starrett (2004), [DOI](https://doi.org/10.1145/974614.974626), [author PDF](https://www2.cs.arizona.edu/~kece/Research/papers/KS04.pdf). Sections 4–5.
- Starrett (2008), *Optimal Alignment of Multiple Sequence Alignments*, [author-hosted dissertation](https://www2.cs.arizona.edu/~kece/Research/papers/KS03.pdf). The historical filename is misleading: the retrieved document identifies itself as the 2008 dissertation. Sections 5.3, 6.1.3–6.1.4, and 9.1; Figures 9.16–9.17.

The repository's question status was already “partial” because of these related results. The source audit found no prior exact proof of the pruning-resistant family in the inspected works. This is a draft novelty assessment, not an exhaustive literature certification. No original author has been contacted.

## Deliverables

- `docs/paper.tex` and `docs/paper.pdf`: six-page draft paper, including all proof arguments, prior-work distinctions, and limitations.
- `lean/OneHotPruning/`: complete proof drafts with literal scoring, literal path/timestamp construction, all four pruning tests, dominance, source-state transition congruence, last-move recovery, and terminal reachable-state lower bound.
- `CLAIM_MAP.md`: exact paper/Lean correspondence and source-model audit.
- `lean/palomar/OneHotPruning/`: independent Challenge, matching Solution, Comparator configuration, and `formalization.yaml` v0.4.
- `checks/verify.py`: independent implementation of the literal source gap-age/score recurrence and pruning comparisons.
- `checks/package_audit.py`: source-only interface, admission, metadata, and package checks.
- `lean/scripts/Audit.lean`: kernel axiom queries to run after compilation.
- `submission.zip`: reproducible submission archive, created by `checks/make_submission.py`.

## Verification status

The mathematics, source formulas, and Lean draft statements have been reviewed by collaborating agents. The independent checker passed **2,726 literal paths**, **98,240 comparisons against all tied extrema**, **314,960 pairwise dominance comparisons**, and the ternary families through `k=5`. It includes boundary cells and both restricted and unrestricted path generation.

**Lean compilation was not run**, as the requested deliverable was a verified draft without compilation. The proof library and Solution contain no `sorry`, `admit`, or custom `axiom` declarations; the Challenge has deliberate theorem placeholders. Comparator, NanoDa, and kernel axiom checks remain unrun. “Reviewed draft” here means mathematical and source/interface review, not machine-certified elaboration. The package is prepared for submission and has not been submitted to Palomar.

## Reproduce the available checks

From this question directory:

```sh
python checks/verify.py
python lean/scripts/sync_interfaces.py --check
python checks/package_audit.py
python checks/make_submission.py
```

To compile and complete formal validation in an environment with network access and the pinned Lean toolchain:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
```

Run the Palomar Comparator using `palomar/OneHotPruning/comparator.json` after building. The configuration compares the independently defined Challenge statements with the Solution and requests NanoDa validation. `PALOMAR.md` records the submission inputs and the checks still to run.

## Scope and remaining work

The proof charges ordinary global affine terminal gaps and preserves the input profile columns. It allows repeated ungapped rows, though every supplied row is nonempty and no column is all gaps. It does not cover free terminal gaps, preprocessing that changes the profiles, additional bound pruning, typical biological performance, or a necessary-and-sufficient classification of all score parameters. The exact maximum number of retained states under all implementation variants remains open. These qualifications are part of the theorem's scope and are reflected in the formal model.
