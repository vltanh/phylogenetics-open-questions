# How many alignment summaries can be optimal?

[Draft paper (PDF)](paper.pdf) · [LaTeX source](paper.tex)

For one fixed pair of sequences, how many different summaries can an exact aligner select as the scoring parameters vary? The paper proves matching worst-case upper and lower bounds for several DNA and protein scoring families. Section 2 explains the construction, Section 3 states the bounds, and Section 4 applies sensitivity certificates to published fly introns and human globins. Section 5 discusses biological accuracy. The examples measure the stability of aligned residue pairs. They use no reference homologies and establish no gain in alignment precision or recall.

**Evolutionary log-odds scores.** For a stationary nucleotide model, score $i,j$ by $\log(P_{ij}(t)/\pi_j)$ and vary its evolutionary parameters, branch length and both affine gap prices. The sharp worst-case number of different optimal score summaries is $\Theta(n^p)$ in every open parameter window meeting the marker inequalities (paper, “Finite-time reversible nucleotide models”). This holds for fully charged global alignment and for fixed-row-count sum-of-pairs alignment.

| Model | Sharp exponent $p$ |
| --- | --- |
| JC69 | $3/2$ |
| K80 (K2P) | $12/5$ |
| T92, K81 (K3P) | $10/3$ |
| F81, TNe | $30/7$ |
| TIMe | $21/4$ |
| HKY85, F84, TN93 | $56/9$ |
| TPM2u, TPM3u, TIM2, TIM3 | $36/5$ |
| TVM, GTR | $55/6$ |

The catalogue gives rigorous lower and upper indices for all 203 exchangeability partitions under uniform and free frequencies. They coincide in 118 of the 406 entries. For example, the SYM exponent lies between $36/5$ and $55/6$. Entries count distinct optimal score functions for one input. The GTR exponent also holds for any **fixed** site-rate distribution giving positive probability to a positive rate, including gamma rates with a fraction of invariant sites. The paper identifies eight further named submodels with the same fixed-law guarantee for their respective exponents. [Full catalogue](reversible_hierarchy.tsv) · [Rank and identity certificates](verify_reversible.py) · [Lean proof of the TN93 power identity](Reversible.lean)

On the published fly introns with the same base frequencies and gap prices, changing only the CT exchangeability from 0.8 (HKY85) to 2 (TN93) changes every optimum from 29 gap positions in seven runs to 15 positions in five runs. The certificate covers the unrounded log-odds scores.

**Theorem 2 covers full symmetric substitution matrices, including different rewards for identity matches.** With HOXD70 on DNA or BLOSUM62 on the 20 canonical amino acids, the following are sharp worst-case counts for one pair of length at most $n$ in every open neighborhood of the stated gap settings.

| What varies | Distinct optimal summaries |
| --- | --- |
| Only gap opening, or only gap extension | $\Theta(n^{2/3})$ |
| Both gap prices with the substitution matrix fixed | $\Theta(n^{3/2})$ |
| Complement-symmetric DNA scores and affine gaps near HOXD70 | $\Theta(n^{21/4})$ |
| Six DNA mismatch scores and affine gaps with equal diagonal rewards, near EDNAFULL | $\Theta(n^{56/9})$ |
| Full symmetric DNA table and affine gaps near HOXD70 | $\Theta(n^{55/6})$ |

The first two rows hold for global, free-end and Smith–Waterman local alignment. The last three give sharp global bounds and lower bounds for local and free-end scoring with positive match rewards. The theorem specifies sufficient inequalities on the entries, and covers fixed-row-count sum-of-pairs global alignment as well. For fixed matrices the summary records the raw sum of residue-pair scores, the number of charged gap positions, and the number of charged runs.

**Two empirical examples, fully charged ends.** On the published fly introns, the HOXD70 optimum at gap cost $400+30l$ has a unique summary under independent relative changes below $141/710$ (19.86%) in the two prices. Exactly one optimal path, with 58 paired positions, persists inside that box. A competing summary first ties when both prices decrease by that fraction. For the canonical human alpha- and beta-globin chains, BLOSUM62 at $11+l$ gives two summaries with nine gap positions and either three or four runs. At opening 11 there are three optimal paths sharing 136 of the 144 position pairs seen across their union. Openings 10.99 and 11.01 select the four- and three-run summaries, respectively. The accompanying script checks every tied summary with exact arithmetic. [Fly introns](https://doi.org/10.1371/journal.pcbi.0020073) · [Alpha-globin](https://www.uniprot.org/uniprotkb/P69905/entry) · [Beta-globin](https://www.uniprot.org/uniprotkb/P68871/entry)

Theorem 1 gives sharp worst-case counts of strictly optimal summaries for three standard DNA substitution models with affine gap penalties. The bounds hold for pairs and for sum-of-pairs alignment of any fixed number of distinct rows. Equal-length anagram rows suffice.

| Substitution classes | Gap statistics | Sharp order at row length $n$ |
| --- | --- | --- |
| One mismatch cost | Positions and runs | $\Theta(n^{3/2})$ |
| Transitions and transversions (Kimura two-class) | Positions and runs | $\Theta(n^{12/5})$ |
| Three Kimura substitution classes | Positions and runs | $\Theta(n^{10/3})$ |

Every fixed open ratio window inside $2e<c_j<2(e+g)$ attains the corresponding order. Here matches cost zero, $c_j$ is the substitution cost, and a gap of length $l$ costs $g+el$. For a positive match score, mismatch penalty $b_j$, opening $O$, and continuation $E$, the condition is $2E<b_j<2O$. It includes the unambiguous EDNAFULL scores and EMBOSS nucleotide gap settings. Common flanks transfer the lower bounds to free-terminal and Smith–Waterman local alignment. The global upper bounds in the table assume uniformly charged ends. The construction also permits exponentially many distinct rows for the lower bounds in row length.

**Published fly introns.** With EDNAFULL +5/−4, gap opening 10, extension 0.5, and charged ends, the 61- and 60-base *Drosophila* CG9935-RA introns of Dewey et al. have three optimal summaries. Lowering the mismatch penalty from 4 to 3.995 selects (12 substitutions, 29 gap positions, 7 runs). Raising it to 4.005 selects (6, 47, 7). With free end gaps at the original scores, the unique summary has 12 substitutions, 25 internal gap positions, six internal runs, and four terminal positions. [Published sequences and study](https://doi.org/10.1371/journal.pcbi.0020073)

**Letter-weighted common subsequences.** When only matching letters earn a score, independent A, C, G and T weights give $\Theta(n^{12/5})$ strictly optimal summaries in every fixed positive ratio window. In general the exponent is $d(d-1)/(d+1)$ for $d$ letters.

**When can blocks be optimized independently?** Insert the same intervening strings in both rows. They can enforce an exact sum of local weighted-LCS optima for every positive letter weighting precisely when, for each letter, the row with fewer copies of that letter never switches strictly from one side to the other across blocks. This includes every list of anagram pairs. For $m$ blocks of maximum length $s\ge2$, the optimal total length of guards that work universally is $\Theta(d(m-1)s)$, with absolute constants. Theorem 8 gives the characterization, Corollary 10 gives the guard-length bound, and Theorem 11 gives the alignment-region bound.

**Eight-base example.** The words `ATACTCGT` and `TAATCCTG` have optimum $w_A+w_C+\max(w_A,w_T)+\max(w_C,w_T)+\max(w_G,w_T)$. All eight regions meet every neighborhood of equal weights.

## Reproduce

With Lean 4.19.0, Python 3.10 or newer and a LaTeX installation, run from this directory

```sh
lake build
python3 verify.py
python3 verify_direct_sum.py
python3 verify_affine.py
python3 verify_matrix.py
python3 verify_reversible.py
python3 verify_reversible.py --all | diff - reversible_hierarchy.tsv
pdflatex paper.tex
pdflatex paper.tex
```

| Result | Verification |
| --- | --- |
| Full-matrix score normalization, calibrated affine optimum, common-flank cancellation, weighted length and marker inequalities | [Matrix.lean](Matrix.lean) |
| Open-cone wall realization, both opening regimes and sharp counts by model rank | [Paper, Theorem 2](paper.pdf) |
| HOXD70 and BLOSUM62 eligibility, exact fly and globin results, and switches with marker residues in the data | [verify_matrix.py](verify_matrix.py) |
| Affine three-state recurrence versus all paths, attainment, common-flank cancellation, score accounting, marker bound, exact elementary switches | [Affine.lean](Affine.lean) |
| Affine block joins, full switches, local and free-end transfer, sharp exponents | [Paper, Theorem 1 and Lemmas 12–13](paper.pdf) |
| K81 five-coordinate switch certificate, charged/free intron summaries and local alignment check | [verify_affine.py](verify_affine.py) |
| Same-alphabet count necessity on assembled strings, common flank cancellation, heavy-letter deficit, crowded interval score bound, projection of tiles and the lower-bound witness | [DirectSum.lean](DirectSum.lean) |
| Exact four-weight score on the two eight-base words, including attainability and an upper bound for every common subsequence | [DNA.lean](DNA.lean), `eight_base_formula` |
| Exact score and maximizing subsequence for the dedicated-separator construction, strict chamber separation and integer change of variables | [Alignment.lean](Alignment.lean), [Reversal.lean](Reversal.lean), [Regions.lean](Regions.lean) |
| Dedicated fence split and exact tagged pair optimum | [Fence.lean](Fence.lean) |
| Universal guard existence, partition by anchors, full direct-sum and polytope identities, asymptotics and multiple-row assembly | Mathematical proofs in the [paper](paper.pdf) |
| Independent exhaustive eight-base enumeration, a DNA orientation guard, a binary guard certificate, and projected optima for eight distinct rows | [verify_direct_sum.py](verify_direct_sum.py) |
| Seven-region pooled-weight DNA example, four-row alignments, and 1,152 further two-block cases | [verify.py](verify.py) |
