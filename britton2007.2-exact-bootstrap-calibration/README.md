# Exact bootstrap calibration for a constrained CFN quartet model

**Status: Partial.** The exact calibration and discrepancy results concern a constrained CFN quartet with known equal pendant fidelities. Unrestricted branch fitting and the authors' typical-data asymptotic approximation remain open.

Partial progress on **`britton2007.2`**: the 2007 proposal to approximate
theoretical maximum-likelihood bootstrap support by normalized profile
likelihood.

The model is explicit: four binary taxa, a **known common pendant fidelity**
`0 < x < 1`, and internal fidelity fitted over `[ymin, 1]`, where
`0 < ymin < 1`. Ties are split uniformly. The result does not cover estimation
of unequal pendant lengths or establish the authors' Bayesian comparison.

## Results

- **Every alignment has a closed-form internal-edge profile optimizer.** The
  optimum is a clipped rational expression; zero counts and boundary optima are
  included. A complete selector follows: either all topologies tie at the star,
  or precisely the most frequent informative split classes maximize likelihood.
- **Exact bootstrap correction.** The rational command-line tool handles all
  pattern counts, integrates the star-tie gate with binomial tails, and sums
  `O(N³)` count states. This is a state count, not a bit-complexity bound.
- **Sharp uniform one-sided discrepancy at every length.** For informative-only
  data, `sup(BS − RP) = 2/3`. An explicit family has
  `BS − RP ≥ 2(K−1)/(3K−2)` for every alignment length `N ≥ 1` and `K > 1`.
- **Fixed-parameter exponential discrepancy.** For counts `(4m,2m,0)` and
  contrast `R`,
  `(1−BS)/(1−RP) ≥ [R²(8/9)³]^m / [4(6m+1)]`.
  All parameters are finite and positive, for example `x=9/10`, `ymin=1/2`,
  giving `R=16561/361`.

These are uniform/data-conditional statements. The witness alignments need not
be typical under a fixed generating tree. A fixed-truth asymptotic statement
where both supports tend to one remains separate.

## Paper and formal draft

- [Complete submission archive](submission.zip), including the manuscript, pinned project, and checks.
- [Manuscript](docs/paper.pdf) and [LaTeX](docs/paper.tex).
- [Proof library](lean/BootstrapCalibration/Main.lean).
- [Independent Challenge](lean/palomar/BootstrapCalibration/Challenge.lean),
  [matching Solution](lean/palomar/BootstrapCalibration/Solution.lean),
  [Comparator configuration](lean/palomar/BootstrapCalibration/comparator.json),
  and [submission metadata](lean/palomar/BootstrapCalibration/formalization.yaml).
- [Theorem map](docs/theorem-map.md), [literature audit](docs/literature.md), and
  [verification record](docs/verification.md).

**Verification status: source-reviewed, uncompiled Lean draft.** No compilation,
kernel axiom audit, Comparator, NanoDa execution, external submission, or human
peer review is claimed. The implementation and Solution contain explicit proofs
without holes; only the independent Challenge contains intentional placeholders.

Every numbered mathematical result has a source correspondence. The CFN pruning
formula is concrete, all eight complement-pair classes are checked, and the
binary bootstrap formula is derived from the same finite iid recursion by
Pascal's identity. The optimized all-pattern Python loop is independently
checked code, not extracted or formally verified code.

## Reproduce exact calculations

```sh
python checks/verify.py
python lean/scripts/check_sources.py
python checks/calibrate.py 0 4 2 0 0 --x 9/10 --ymin 1/2
python checks/calibrate.py 6 3 1 0 2 --x 1/2 --ymin 1/2
```

The five counts are the constant complement-pair, the three informative splits
`12|34`, `13|24`, `14|23`, and all singleton complement-pairs combined.
The output provides exact rational and decimal values of the internal profile
shifts, normalized profiles, and theoretical bootstrap supports.

Optional later compilation and submission checks:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/BootstrapCalibration/comparator.json
```

These commands are recorded for future validation and were not run in this task.
The project path for submission is
`britton2007.2-exact-bootstrap-calibration/lean`.

## Remaining scope and attribution

The main open directions are unrestricted branch-length estimation, unequal
pendant lengths, typical-data asymptotics, more taxa, and a justified comparison
with Bayesian posterior probabilities. The original source is
[Britton et al. (2007)](https://doi.org/10.1093/imammb/dqm008). The earlier general
distinction between Bayesian and bootstrap support belongs to
[Svennblad et al. (2006)](https://doi.org/10.1080/10635150500481648).
Novelty of the constrained-model characterization remains subject to specialist
review; the search was targeted, not exhaustive.

The-Anh Vu-Le directed the research. OpenAI Codex drafted the arguments, Lean
source, implementation, and manuscript; a separate agent reviewed the package.
No person is represented as having checked the proof line by line.

Apache-2.0; see [LICENSE](LICENSE).
