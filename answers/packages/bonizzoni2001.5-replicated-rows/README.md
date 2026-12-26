# Approximation by guide pairs for metric sum-of-pairs alignment

**Partial answer to `bonizzoni2001.5`.** For observed type frequencies $p_i$, pair distances $D_{ij}$ and independent indices of law $p$, put $S=\sum_i p_i^2$, $W=\mathbb E D_{ij}$ and $T=\mathbb E(p_i p_j D_{ij})$. When $W>0$, stars give ratio at most $2(W-T)/((1+S)W)\le 2-S$. Extending fixed pair alignments gives a uniform improvement below two on a fixed alphabet when pairs of sufficiently small alignment ambiguity contribute a fixed positive fraction of $W$. A separate bound applies when $W$ is at least a positive constant times mean word length for a fixed metric. Identical inputs are exact.

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Guide algorithm](guide.py) · [Checks](check.py) · [Lean statements](lean/palomar/GuideSP/Solution.lean)

## What the guides certify

Fix a minimum pair alignment and independently align each input word to that profile. At each column, two independent draws from the output rows agree with probability at least $1/q$, where $q$ includes the gap. This saves at least a $1/q$ fraction of the guide distance in the cost bound.

The ambiguity $\alpha_{ij}$ is the maximum discrepancy over all placements of word $j$ on word $i$, less a penalty $\lambda$ times its excess over minimum pair cost. Set $H=\mathbb E[D_{ij}/q-\alpha_{ij}]_+$, taking the positive part before averaging. For fixed $\lambda\ge0$, if $H\ge\rho W$ with $\rho>0$ the approximation factor is at most $2-2\rho/(2+\lambda+\rho)$. The manuscript gives the slot recurrence and a sparse family with zero ambiguity at $\lambda=2$.

The algorithm uses the unweighted metric objective with arbitrary gaps. Its uniform bounds need a frequency, edit density or guide condition. Guide pairs can certify a fixed improvement even for all distinct words with sparse edits. A fixed ratio below two for general inputs remains open.

[Bonizzoni and Della Vedova](https://doi.org/10.1016/S0304-3975(99)00324-2) give the duplicate lemma and ask for a uniform improvement. [Gusfield](https://doi.org/10.1007/BF02460299) proves the center-star guarantee. [Bafna, Lawler and Pevzner](https://doi.org/10.1016/S0304-3975(97)00023-6) analyze alignments of fixed-size subsets. The [star refinement package](../carrillo1988.5-star-refinement/README.md) studies insertion slots for prescribed spokes.

## Alignment and checks

Give `guide.py` ungapped strings. Distinct symbols cost one by default. The optional `costs` table is a nested dictionary including the gap `-`, with integer or rational string entries. The penalty applies to alternative pair paths. The program reports the best alignment and its normalized ordered score, the lower bound $W$, the guide savings $R_*$ and $H$, and the approximation bounds. For identical inputs it returns their common placement directly.

```sh
echo '{"words":["abb","aaa","","bb","abb"],"penalty":2}' | python3 -B guide.py
python3 -B check.py
cd lean
lake build
lake env lean scripts/Audit.lean
```

The checks enumerate small pair paths and profile extensions, test the merge by projection and compare the certificates with a full alignment recurrence. They include empty and repeated words, tied paths and nonuniform gap costs.

## Verification

Lean proves the star averages, density and guide inequalities, preservation of the individual extensions by the merge, the product metric and transfer bounds, a path bound and the approximation ratios. The manuscript identifies the word and slot costs, derives the dynamic programs and polynomial running time, and establishes the displacement and counting hypotheses in the separated-site example.

The [Challenge](lean/palomar/GuideSP/Challenge.lean) contains statement placeholders for the [comparator](lean/palomar/GuideSP/comparator.json). The audit covers the library and Solution.

| Declaration in `GuideSPChallenge` | Manuscript |
|---|---|
| `spokes` | Theorem 1, star cost |
| `blend` | Theorem 1, symmetric average |
| `frequency` | Theorem 1, corrected frequency factor |
| `original` | Theorem 1, bound in terms of squared frequencies |
| `collision` | Lemma 2, symbol agreement |
| `profileColumn` | Lemma 2, column saving |
| `profile` | Lemma 2, full profile |
| `squareColumn` | Theorem 1, saving at a center letter |
| `occupied` | Theorem 1, nongap charge |
| `directions` | Theorem 1, direction reversal |
| `density` | Theorem 1, edit density factor |
| `productDist` | Section 4, metric on scripts |
| `transfer` | Theorem 4, extension costs under a change of script |
| `slotSteps` | Section 4, path upper bound |
| `stability` | Section 4, ambiguity charge |
| `direct` | Theorem 3, profile savings |
| `reliable` | Theorem 4, average stability |
| `ratio` | Theorem 4, elimination of the unknown optimum |
| `subTwo` | Theorem 4, fixed saving |
| `preserve` | Section 1, merging along a profile |
| `pin` | Proposition 5, positions of paired bits |
| `separated` | Proposition 5, discrepancy and pair cost |
