# Logarithmic sequence length with an isolated slow site rate

**Partial answer to `daskalakis2011.4` and `daskalakis2006.2`.** Let independent site multipliers have a common law with mass at least $p>0$ at $1$ and all other mass on $[1+\eta,\infty)$ for fixed $\eta>0$. With a supplied lower bound $p$, an independent pilot identifies disjoint short paths. Scoring test sites on these paths isolates the slow class without knowing $\eta$. For sufficiently large binary trees on the short-branch CFN or Jukes–Cantor grids at the slow rate, a polynomial-time estimator recovers the unrooted topology from $O(\log n+\log(1/\delta))$ sites with error at most $\delta$. The fast part can have unbounded support.

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Site selection](select_sites.py) · [Checks](check.py) · [Lean statements](lean/palomar/SlowSites/Solution.lean)

## Which rates can be separated?

The logarithmic bound holds when the slowest rate has positive mass separated from every faster rate. At the slow rate, lengths lie on a fixed grid in $[f,g]$ with $f>0$ and $g<(\log 2)/4$ for CFN or $g<(\log 2)/8$ for Jukes–Cantor. A general rate distribution without an isolated component and the general reversible model remain open here.

The proof uses [Mossel and Roch's short-pair construction](https://doi.org/10.1007/s00285-012-0571-4). It compares the first retained sites in input order to the first genuinely slow sites. Whenever classification succeeds these give the same input to the [single-rate algorithm](https://doi.org/10.1007/s00440-009-0246-2). Its error is evaluated before conditioning on classification.

## Running the selection procedure

Give `select_sites.py` an independent pilot and test block. A row is a site and each entry is a sign at a leaf in the same order across rows. For Jukes–Cantor use a fixed partition into equal halves to form signs and pass the original letters at the chosen indices to the tree estimator. The thresholds `pick` and `remove` satisfy the inequalities in Section 2. The example illustrates the data format. The program returns zero-based test indices, the retained leaf pairs and the sign scores. The single-rate estimator and block voting are separate from this preprocessing step.

```sh
echo '{"pilot":[[1,1,1],[1,1,-1]],"test":[[1,-1,1],[1,1,-1]],"pick":"1/2","remove":"1/4"}' | python3 -B select_sites.py
python3 -B check.py
cd lean
lake build
lake env lean scripts/Audit.lean
```

The tests enumerate small unrooted binary trees, check path geometry and exact sign moments, and exercise ties, the inclusion threshold and empty scans.

## Verification

Lean proves the sparse scan and separation inequalities from explicit geometry bounds, the factorization of path scores from edge moments, concentration, pilot and site-selection bounds, conditional error transfer, the slow-count tail, voting and the block length inequality. The manuscript derives the geometry and edge law for binary trees, integrates over latent rates and chooses the asymptotic parameters. The single-rate reconstruction theorem is a published input.

The [Challenge](lean/palomar/SlowSites/Challenge.lean) holds the independent statement placeholders for the [comparator](lean/palomar/SlowSites/comparator.json). The audit checks the library and Solution.

| Declaration in `SlowSitesChallenge` | Manuscript |
|---|---|
| `thinning` | Lemma 2, greedy scan and packing |
| `margin` | Lemma 3, rate separation |
| `classify` | Lemma 3, exact slow indices |
| `concentration` | Section 4, exponential concentration |
| `pilotBound` | Proposition 4, pilot bound |
| `selectionBound` | Proposition 4, classification on disjoint paths |
| `transfer` | Proposition 4, error conditional on test rates |
| `shortfall` | Proposition 4, slow-count tail |
| `amplify` | Theorem 1, independent block voting |
| `lengthBound` | Theorem 1, sequence cost of repeated blocks |
| `binaryFactors` | Section 2, factorization for sign variables |
| `pathPanel` | Section 2, path products from edge moments |
