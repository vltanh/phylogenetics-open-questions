# Calibrating regional gap extension from anchored length contrasts

Kjer, Roshan and Gillespie propose finding conserved RNA anchors, using length variation between them to lower regional gap costs, and using length dispersion in a data-exclusion criterion. [Source, pp. 137–138](https://doi.org/10.1525/california/9780520256972.003.0007)

The method finds a maximum nonoverlapping chain of shared motifs that occur once per row. It uses the mean absolute contrast of ungapped regional lengths to set a decreasing gap-extension slope, with an independent opening parameter. The prototype minimizes the anchored affine center-star score, with a common prescribed center or a center that varies between regions. Its optional length flag for a prespecified taxon uses conservative ranks and has a finite-sample guarantee under exchangeability. A flag quantifies length incompatibility under the declared calibration and can be used to abstain on that taxon's region. Homology inference and empirical calibration on structured RNA datasets remain separate questions.

- [Manuscript](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Executable aligner and reporter](checks/regional.py) and [independent checks](checks/verify.py)
- [Lean proofs](lean/RegionalGap/Results.lean) and [standalone Palomar archive](submission/palomar-submission.tar.gz)

## Replay

Use Python 3.10 or later. The aligner reads unaligned FASTA and writes synchronized gapped FASTA and a JSON report.

```sh
python3 checks/verify.py
python3 checks/regional.py input.fa --anchor-width 8 --alignment out.fa --report out.json
```

The default costs use an opening charge of 2 and mismatch charge of 3. In every window the extension charge is fitted as the negative logarithm of the geometric parameter, clamped into `[0.03, 0.98]`. The report lists the anchors, chosen center and all regional slopes. Pass `--center TAXON` to prescribe one center for every window. The default picks a best center separately in each window by pairwise dynamic programming. This minimizes the sum of the resulting window-specific star losses. The exact center-star objective compares each row to its center.

Pass `--target TAXON --alpha 1/20` to request the conservative flag for a named taxon selected before the length analysis. The report includes rank probabilities for each row and an adjusted flag for that target in each window. Interpret the adjusted flags only under exchangeability within the calibration set. The FASTA preserves all input residues so the report can be reviewed before excluding a region.

The checks compare affine and center-star optima against exhaustive searches. They also check anchor chains, the geometric factorization, fitted slopes and conservative ranks, including ties.

## Formalization

Lean proves the net and canceled gap identity, geometric factorization, calibration equation and monotonicity, optimal gap burden monotonicity, and the deterministic conservative rank bound. The manuscript proves the anchor-chain and center-star algorithms and the exchangeability interpretation of the rank bound.

```sh
python3 checks/package_submission.py
(cd submission && sha256sum -c SHA256SUMS)
```
