# Exact historical-candidate growth for concave-gap alignment

**Question:** `waterman1984.1` (1984). **Result:** a sharp deterministic worst-case answer
to the literal historical-set question, with a reviewed Lean draft. No Lean compilation
or kernel verification was performed.

For every identical sequence pair, over any alphabet, let `D(i,j)` be the true block-gap
alignment cost between its prefixes. If substitution costs are nonnegative with zero
diagonal, and the real-valued gap cost `w` is nondecreasing and subadditive with `w(0)=0`,
then

```
D(i,j) = w(|i-j|).
```

Waterman's historical set contains each index `l` for which opening a length-one gap
attains the horizontal minimum at column `l+1`. Its exact membership condition is

```
l ≤ i  or  w(l+1-i) = w(l-i) + w(1).
```

If `w(k+1) < w(k)+w(1)` for every positive `k`, this gives

```
S_m(i) = {0, ..., min(i+1,m)-1},      |S_m(i)| = min(i+1,m).
```

The fixed gap cost **`w(k)=k+k/(k+1)`** is strictly increasing, unbounded, strictly
concave, and strictly subadditive on positive arguments. Thus the historical set has
the maximum possible **`m` elements** on row `m`, for every length `m`. Admissions
before/on the diagonal are unique: this growth does not depend on ties or affine costs.

For the explicit retrospective scan model
`C_n = Σ(i=1..n) Σ(j=1..n) |S_j(i)|`, the exact identity is

```
3 C_n + n = n³ + 3n².
```

This is a cubic lower bound for implementations that inspect every historical candidate.
It is not the complete operation count of an implementation: deciding whether a fresh
candidate is admitted may involve additional inspections.

The same maximal growth occurs for **completely mismatching homopolymers**. With the fixed
gap cost above and every available pairing costing `2r`, for any `0 ≤ r ≤ 1`, the actual
optimum is

```
D_r(i,j) = 2r min(i,j) + w(|i-j|).
```

Subtracting the potential `r(i+j)` turns every paired-symbol cost into zero and the gap
cost into `(1-r)k+k/(k+1)`. This remains strictly increasing and subadditive, so the
historical sets, strict admissions and permanent domination are unchanged. The proof
applies to every actual alignment path. In particular, `A...A` against `B...B`, with
`A ≠ B` and mismatch cost anywhere in `[0,2]`, has the same linear candidate growth.

## Source fidelity and prior work

[Waterman (1984), p. 336](https://doi.org/10.1016/S0022-5193(84)80037-5) defines the
historical set and asks whether its size grows logarithmically. The next paragraph
introduces a separate removal/suspension rule. [Miller–Myers (1988), p. 98](https://doi.org/10.1016/S0092-8240(88)80016-8)
already reported frequent cubic behavior empirically, particularly for similar sequences,
and provided better algorithms. This note supplies an exact all-length theorem and formal
proof draft; it does not claim priority for noticing cubic behavior.

The manuscript also proves that each new candidate on this family **permanently dominates
all older candidates**. A suitable pruning implementation retains one best candidate.
Consequently the result does not decide `waterman1984.2`, which concerns the additional
pruning refinement. The original size question specifies no probability model;
average growth under independent random sequences remains outside this result.

Primary sources read for this package:

- [Waterman's author PDF](https://dornsife.usc.edu/msw/wp-content/uploads/sites/236/2023/09/msw-053.pdf), especially pp. 335–336.
- [Miller and Myers' author PDF](https://publications.mpi-cbg.de/Miller_1988_5426.pdf), especially pp. 98–101.

## Paper, code and submission

- [Manuscript source](docs/paper.tex) and [PDF](docs/paper.pdf).
- [Definitions](lean/WatermanCandidates/Defs.lean), [alignment and candidate proofs](lean/WatermanCandidates/Main.lean),
  [counting](lean/WatermanCandidates/Counting.lean), [strictly concave witness](lean/WatermanCandidates/Example.lean).
- [Constant-pairing and mismatching-homopolymer extension](lean/WatermanCandidates/Homopolymers.lean).
- Independent [Challenge](lean/palomar/WatermanCandidates/Challenge.lean), matching
  [Solution](lean/palomar/WatermanCandidates/Solution.lean),
  [Comparator configuration](lean/palomar/WatermanCandidates/comparator.json), and
  [v0.4 metadata](lean/palomar/WatermanCandidates/formalization.yaml).
- [Submission ZIP](submission.zip) and [submission manifest](SUBMISSION.json).
- [Verification record](VERIFICATION.md) and [22-target paper map](checks/targets.json).

The standalone ZIP selects `lean` as the project path. Dependencies are pinned by the
toolchain and Lake manifest. The prepared package has not been submitted to Palomar.

The portable [submission.zip](submission.zip) contains the manuscript and Lean project. Rebuild it with `python3 checks/package.py`.

## Validation

The mathematical proofs and formalization were reviewed as drafts. All proof-library and
Solution declarations have complete proof scripts, without `sorry`, `admit`, or added
axioms; only the independent Challenge has deliberate placeholders. **No Lean build,
axiom-check execution, Comparator run, or NanoDa run is claimed.**

The independent exact-rational checker evaluates the original dynamic program, not the
closed-form answer: 1,524 input/scoring combinations, 58,332 prefix values, 49,104
horizontal minima, 49,104 candidate memberships, 53,760 strict-admission inequalities,
141,216 permanent-domination inequalities, and 1,143 scan identities passed.
It includes all binary identical words of lengths 0–6, four gap functions (including
ordinary linear costs to check the equality branch), and three substitution tables.
Another 66 completely mismatching homopolymer cases, through length 10 and six mismatch
costs including both endpoints, passed 3,036 prefix values, 2,640 minima, 2,640 candidate
memberships and 15,444 strict-comparison checks.

Run the checks from the repository root:

```sh
python waterman1984.1-candidate-growth/checks/verify.py
python waterman1984.1-candidate-growth/checks/verify_sources.py
python waterman1984.1-candidate-growth/checks/package.py
```

For later formal verification:

```sh
cd waterman1984.1-candidate-growth/lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/WatermanCandidates/comparator.json
```

Build the manuscript with `pdflatex paper.tex` twice in `docs/`.

## Credits and license

The-Anh Vu-Le directed the work. OpenAI Codex drafted the proof, Lean scripts, checks and
manuscript. Independent human review and exhaustive publication-priority checking remain
outstanding. Apache-2.0; see [LICENSE](LICENSE).
