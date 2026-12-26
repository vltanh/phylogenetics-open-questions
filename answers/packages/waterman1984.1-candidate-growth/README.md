# Exact historical-candidate growth for concave-gap alignment

**Question:** `waterman1984.1` (1984). **Result:** a sharp deterministic worst-case answer
to the literal historical-set question. The pinned Lean build, axiom audit, and Comparator
replay in Lean and Nanoda passed all 22 targets.

**Classification:** the historical worst-case answer is **Solved / Literature**:
[Altschul's 1987 thesis, pp. 44–45](https://hdl.handle.net/1721.1/102708), already gives
the identical-string construction and linear candidate counts. We checked that argument
against Waterman's literal set definition. Our general gap-law characterization, fixed
strictly concave witness, exact scan identity and constant-pairing extension remain
**Claimed** contributions; their formal verification does not establish publication priority.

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
and provided better algorithms. Earlier, [Altschul (1987), pp. 43–45](https://hdl.handle.net/1721.1/102708),
gave an explicit identical-homopolymer construction and the counts
`|S_i| = min(i+1,j)` and `|T_j| = min(i,j+1)` for the historical algorithm. This is
the same linear-growth obstruction. This package credits that proof and supplies a
general all-length characterization, an explicit strict gap law and Lean verification.

The source's stated monotonicity condition alone does not imply its exact post-diagonal
count for every degenerate gap law: affine equality can admit more candidates. Our
`GapLaw` plus strict unit-subadditivity hypotheses make the exact equality explicit,
and the fixed `exampleGap` satisfies them. The pre-diagonal admissions already refute
the logarithmic worst-case conjecture. No average-case claim in the thesis is used.

The manuscript also proves that each new candidate on this family **permanently dominates
all older candidates**. A suitable pruning implementation retains one best candidate.
Consequently the result does not decide `waterman1984.2`, which concerns the additional
pruning refinement. The original size question specifies no probability model;
average growth under independent random sequences remains outside this result.

Primary sources read for this package:

- [Waterman's author PDF](https://dornsife.usc.edu/msw/wp-content/uploads/sites/236/2023/09/msw-053.pdf), especially pp. 335–336.
- [Altschul's MIT thesis](https://hdl.handle.net/1721.1/102708), Chapter III, pp. 43–46; the historical proof is on pp. 44–45.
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
- [Paper and literature audit](docs/AUDIT.md), [kernel receipt](checks/kernel-verification.json)
  and [source review](checks/source-review.json).

The standalone ZIP selects `lean` as the project path. Dependencies are pinned by the
toolchain and Lake manifest. The prepared package has not been submitted to Palomar.

The portable [submission.zip](submission.zip) contains the manuscript and Lean project. Rebuild it with `python3 checks/package.py`.

## Validation

The build and declaration audit passed with only standard Lean axioms. Comparator replay
checked every target against the independent Challenge, whose 22 statements contain
deliberate placeholders. [Verification record](VERIFICATION.md).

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
python3 drafts/waterman1984.1-candidate-growth/checks/verify.py
python3 drafts/waterman1984.1-candidate-growth/checks/verify_sources.py
python3 drafts/waterman1984.1-candidate-growth/checks/package.py
```

Run the Lean checks with the pinned dependencies:

```sh
cd drafts/waterman1984.1-candidate-growth/lean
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
