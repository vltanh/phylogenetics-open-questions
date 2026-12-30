# Global parsimony on exact score layers by leaf flips

For distinct binary trees $T,S$ on the same $n$ labelled leaves, $T$ has strictly lower total score on the binary characters of exact score $k$ on $T$ if $k=1$, if $k=2$ and $n\ge9$, if $k=3$ and $n\ge21$, or if $k\ge1$ and $3n\ge25k+1$. A direct count of leaf flips gives the score-two threshold without a finite base search.

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Original question](../../../questions/fischer2025-correctness.2.json) · [Published results](../fischer2025-correctness.3-global-scope/README.md)

## Score comparison

Count both complementary characters. The total shortfall below each cutoff is the same on every binary tree. This bounds losses on a fixed generating layer by the positive excess on earlier layers. Single-leaf flips transfer enough positive excess to the next layer. In particular, the strict comparison holds throughout [Fischer's Theorem 3](https://doi.org/10.1007/s00026-024-00725-y) and the [question for $n\ge20k$](https://doi.org/10.1007/s00026-022-00627-x). Sections 1 to 3 give an independent proof of [Fischer's score-two theorem](https://doi.org/10.1016/j.ympev.2019.03.013).

Run `python3 -B check.py` for a bitwise Fitch calculation on every labelled competitor at eight and nine leaves. Generators range over rooted shapes away from a distinguished leaf. Its color fixes the complement convention. A minimum-cost recursion checks the scores for every generating shape. The tests include the drift bounds by color, marked split losses and the sign of the minimum score gap.

## Proof map

Lean proves the local Fitch identities and split separation, then derives the flip bounds, the score-two comparison, the recurrence and Theorem 1 for finite score functions with the stated inputs. The manuscript supplies the tree interpretation, global incidence equations, boundary implication, equal distributions, missing split, compatibility and flip interpretation. The Lean model takes these graph inputs as hypotheses.

The [model](lean/GlobalFlips/Model.lean) records the equations of Lemma 1. The `boundary` field concerns a single color, and `root` includes the internal opposed edges. [Messages](lean/GlobalFlips/Messages.lean) encodes the colors by 0 and 1 and ambiguity by 2. In [Local](lean/GlobalFlips/Local.lean), `fromSplits` derives the required separation from compatibility, and `vertex` checks the local incidences. The [general bound](lean/GlobalFlips/Margin.lean) needs only the coarser [profile](lean/GlobalFlips/Defs.lean).

From `lean/` run `lake build` and `lake env lean scripts/Audit.lean`. The audit covers the library and [Solution](lean/palomar/GlobalFlips/Solution.lean). The [Challenge](lean/palomar/GlobalFlips/Challenge.lean) imports definitions and uses statement placeholders for the independent comparison.

| Declaration in `GlobalFlipsChallenge` | Manuscript or source |
|---|---|
| `vertex` | Section 2, Fitch incidences |
| `associative` | Section 1, score distribution |
| `shift` | Section 3, compatible splits |
| `separate` | Section 3, compatible splits |
| `fromSplits` | Sections 1 and 3, character and split inputs |
| `lowerSlope` | Section 4, directed flip bounds |
| `lower` | Section 4, directed flip bounds |
| `localFlow` | Section 4, directed flip bounds |
| `reverseCost` | Section 4, directed flip bounds |
| `byColour` | Section 2, Lemma 1 |
| `driftIdentity` | Section 2, Lemma 1 |
| `profile` | Section 2, Lemma 1 |
| `pairData` | Section 2, Lemma 1 |
| `transport` | Section 4, reversal and Lemma 2 |
| `recurrence` | Section 4, reversal and Lemma 2 |
| `difference` | Section 4, shortfall and induction |
| `initial` | Section 1, base layers |
| `growth` | Section 4, shortfall and induction |
| `globalBound` | Section 4, shortfall and induction |
| `outflow` | Section 3, marked charge |
| `edgeBound` | Section 3, marked charge |
| `incoming` | Section 3, strict score-two gap |
| `cost` | Section 3, strict score-two gap |
| `positiveTwo` | Section 3, strict score-two gap |
| `scoreTwo` | Section 3, strict score-two gap |
| `scoreOne` | Section 1, missing split |
| `scoreThree` | Theorem 1 and Section 4 |
| `twenty` | Theorem 1 and Section 4 |
| `fischer` | Theorem 1 and Section 4 |
