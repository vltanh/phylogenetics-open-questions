# Decoding cuts from the occupied columns of a multiple alignment

**Draft resolution of `just2001.1`.** For the Just and Della Vedova letter table and any fixed polynomial-time evaluable rational gap tariff attaining a positive minimum $g$ at length $d$, unrestricted and gap-0 sum-of-pairs score thresholds are NP-complete and neither minimization problem admits a PTAS unless $\mathrm P=\mathrm{NP}$. For a cubic graph on $k$ vertices with $B=2gk/3$ integral, equal-length words of length $O(k^2)$ have optimum $2gk^2+BU_*$, where $U_*$ is the minimum number of uncut edges. Every alignment yields a cut whose benchmark costs at most the alignment score.

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Reduction](gapcut.py) · [Checks](check.py) · [Lean statements](lean/palomar/GapCut/Solution.lean)

## Published result

Just and Della Vedova prove MAX SNP-hardness of unrestricted and gap-0 sum-of-pairs alignment on equal-length words. Only $A,T$ mismatches in either order cost one, all other letter pairs cost zero, and every nonempty run in either projected row costs two, including terminal runs. Projection deletes common gap columns before identifying runs. Gap-0 allows shifts without internal gaps. See [Just, p. 617](https://doi.org/10.1089/106652701753307511), [Just and Della Vedova](https://doi.org/10.1287/ijoc.1040.0093) and [Theorem 3(b,c) in their manuscript](https://citeseerx.ist.psu.edu/document?doi=0bf1c0e2d374a6baa2fd904c9281138d7836ce31&repid=rep1&type=pdf#page=8).

## Decoding the cut

A support is the set of columns occupied by a row. Make a cut for each row by taking the vertices whose words have that support. The best of these cuts has a benchmark alignment of no greater cost than the input alignment. This holds even if a word and its mirror share a support. A factor $1+\delta$ alignment loses at most $5\delta$ of the maximum cut size.

The [unit-run argument](../just2001.1-capped-gap-hardness/README.md) applies to tariffs with $H(1)=2$ and $H(j)\ge2$ for every positive $j$. A tariff cheapest at length $d$ uses offsets $0,d$ and slot spacing $d+1$. Strictly positive rational tariffs that level off at a finite length always have such a minimum.

## Reproduction

The Python checks use the standard library and exact rational arithmetic. They enumerate support partitions for the complete graph on four vertices, compare benchmark scores for all cuts of the test graphs, and score alignments with internal gaps by direct projection.

```sh
python3 -B check.py
cd lean
lake build
lake env lean scripts/Audit.lean
```

## Verification

Lean proves the support and marker formulas, the exact benchmark, the decoder bound for every alignment in this representation, the relative error transfer and existence of a minimum for positive eventually constant tariffs. The manuscript interprets the column function and run coverage on words, verifies feasibility and gives the polynomial-time reductions and hardness consequences.

[Challenge](lean/palomar/GapCut/Challenge.lean) contains statement placeholders for the [comparator](lean/palomar/GapCut/comparator.json). The axiom audit covers the library and Solution.

| Declaration in `GapCutChallenge` | Manuscript |
|---|---|
| `run` | Lemma 2, one projected row |
| `gapBound` | Lemma 2, total gap price |
| `endPrice` | Lemma 3, end runs |
| `unique` | Lemma 3, shifted marker separation |
| `weights` | Lemma 2, slot counts |
| `mismatch` | Lemma 2, mismatch lower bound |
| `shifted` | Lemma 3, exact mismatch cost |
| `cap` | Section 3, support multiplicity |
| `exactBudget` | Section 3, gap and mirror charges |
| `attainable` | Lemma 3, opposite shifts |
| `edge` | Section 3, row choices leaving an edge uncut |
| `average` | Section 3, average cut size estimate |
| `selectRow` | Section 3, row selection |
| `decode` | Theorem 1, support decoder |
| `optimum` | Theorem 1, lower bound from an optimal cut |
| `loss` | Corollary 4, relative cut loss |
| `capped` | Section 1, existence of a positive minimum |
| `upper` | Lemma 3, benchmark score |
| `reduction` | Theorem 1, arbitrary occupied columns |
| `incidence` | Section 3, cubic incidence identity |
| `fixed` | Section 4, fixed charge specialization |
