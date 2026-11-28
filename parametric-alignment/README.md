# Sharp local bounds for parametric sequence alignment

[Draft paper (PDF)](paper.pdf) · [LaTeX source](paper.tex)

Theorem 9 gives sharp worst-case counts of strictly optimal summaries for three standard DNA substitution models with affine gap penalties. The bounds hold for pairs and for sum-of-pairs alignment of any fixed number of distinct rows. Equal-length anagram rows suffice.

| Substitution classes | Gap statistics | Sharp order at row length $n$ |
| --- | --- | --- |
| One mismatch cost | Positions and runs | $\Theta(n^{3/2})$ |
| Transitions and transversions (Kimura two-class) | Positions and runs | $\Theta(n^{12/5})$ |
| Three Kimura substitution classes | Positions and runs | $\Theta(n^{10/3})$ |

Every fixed open ratio window inside $2e<c_j<2(e+g)$ attains the corresponding order. Here matches cost zero, $c_j$ is the substitution cost, and a gap of length $l$ costs $g+el$. For a positive match score, mismatch penalty $b_j$, opening $O$, and continuation $E$, the condition is $2E<b_j<2O$. It includes the unambiguous EDNAFULL scores and EMBOSS nucleotide gap settings. Common flanks transfer the lower bounds to free-terminal and Smith–Waterman local alignment. The global upper bounds in the table assume uniformly charged ends. The construction also permits exponentially many distinct rows for the lower bounds in row length.

**Published fly introns.** With EDNAFULL +5/−4, gap opening 10, extension 0.5, and charged ends, the 61- and 60-base *Drosophila* CG9935-RA introns of Dewey et al. have three optimal summaries. Lowering the mismatch penalty from 4 to 3.995 selects (12 substitutions, 29 gap positions, 7 runs). Raising it to 4.005 selects (6, 47, 7). With free end gaps at the original scores, the unique summary has 12 substitutions, 25 internal gap positions, six internal runs, and four terminal positions. [Published sequences and study](https://doi.org/10.1371/journal.pcbi.0020073)

**Letter-weighted common subsequences.** When only matching letters earn a score, independent A, C, G and T weights give $\Theta(n^{12/5})$ strictly optimal summaries in every fixed positive ratio window. In general the exponent is $d(d-1)/(d+1)$ for $d$ letters.

**When can blocks be optimized independently?** Insert the same intervening strings in both rows. They can enforce an exact sum of local weighted-LCS optima for every positive letter weighting precisely when, for each letter, the row with fewer copies of that letter never switches strictly from one side to the other across blocks. This includes every list of anagram pairs. For $m$ blocks of maximum length $s\ge2$, the optimal total length of guards that work universally is $\Theta(d(m-1)s)$, with absolute constants. Theorem 5 gives the characterization, Corollary 7 gives the guard-length bound, and Theorem 8 gives the alignment-region bound.

**Eight-base example.** The words `ATACTCGT` and `TAATCCTG` have optimum $w_A+w_C+\max(w_A,w_T)+\max(w_C,w_T)+\max(w_G,w_T)$. All eight regions meet every neighborhood of equal weights.

## Reproduce

With Lean 4.19.0, Python 3 and a LaTeX installation, run from this directory

```sh
lake build
python3 verify.py
python3 verify_direct_sum.py
python3 verify_affine.py
pdflatex paper.tex
pdflatex paper.tex
```

| Result | Verification |
| --- | --- |
| Affine three-state recurrence versus all paths, attainment, common-flank cancellation, score accounting, marker bound, exact elementary switches | [Affine.lean](Affine.lean) |
| Affine block joins, full switches, local and free-end transfer, sharp exponents | [Paper, Theorem 9 and Lemmas 10–11](paper.pdf) |
| K81 five-coordinate switch certificate, charged/free intron summaries and local alignment check | [verify_affine.py](verify_affine.py) |
| Same-alphabet count necessity on assembled strings, common flank cancellation, heavy-letter deficit, crowded interval score bound, projection of tiles and the lower-bound witness | [DirectSum.lean](DirectSum.lean) |
| Exact four-weight score on the two eight-base words, including attainability and an upper bound for every common subsequence | [DNA.lean](DNA.lean), `eight_base_formula` |
| Exact score and maximizing subsequence for the dedicated-separator construction, strict chamber separation and integer change of variables | [Alignment.lean](Alignment.lean), [Reversal.lean](Reversal.lean), [Regions.lean](Regions.lean) |
| Dedicated fence split and exact tagged pair optimum | [Fence.lean](Fence.lean) |
| Universal guard existence, partition by anchors, full direct-sum and polytope identities, asymptotics and multiple-row assembly | Mathematical proofs in the [paper](paper.pdf) |
| Independent exhaustive eight-base enumeration, a DNA orientation guard, a binary guard certificate, and projected optima for eight distinct rows | [verify_direct_sum.py](verify_direct_sum.py) |
| Seven-region pooled-weight DNA example, four-row alignments, and 1,152 further two-block cases | [verify.py](verify.py) |
