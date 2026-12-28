# How natural selection changes the ABBA–BABA statistic on a finite panel

[Manuscript](docs/paper.pdf) · [Source](docs/paper.tex) · [Lean statements](lean/palomar/DSelection/Challenge.lean) · [Proof map](docs/FORMALIZATION.md) · [Verification](VERIFICATION.md)

[Durand et al. (2011, p. 2250)](https://doi.org/10.1093/molbev/msr048) ask how selection affects $D$, particularly with few loci. Selection favoring every derived allele can make all derived frequencies rise in a sister population while the conditional mean of the sampled statistic falls. This occurs under arbitrarily weak additive diploid selection at three linked sites. A coordinatewise increase under a coupling of chromosomes instead orders every conditional upper tail. The finite-panel response formulas distinguish observation probability, the ratio of expected counts and the conditional law.

Write $A$ and $B$ for ABBA and BABA counts. A panel gives $\widehat D=(A-B)/(A+B)$ when $A+B>0$. In the [linked example](code/linked.json) the neutral mean is zero. After selection, the ratio of expected counts is positive while the conditional mean is negative. Three sites are minimal for this reversal with initially independent and identically distributed sister samples, an independent third chromosome, nondecreasing marginal fitness and nondecreasing derived frequencies at every site.

## Calculate a panel law

```sh
python3 -B code/selection.py code/linked.json
python3 -B code/selection.py code/history.json --optimize
python3 -B code/finite_loci.py code/reversal.json --threshold 1/3 --distribution
```

Use Python 3.10 or later. The programs read integers, decimal numbers and rational strings exactly. An undefined ratio is reported as `null`.

* [Linked haplotypes](code/linked.json) use a shared `base` law on binary strings, symmetric diploid `viability` in the second population and an independent `mask_law` for the third chromosome. A one denotes a derived allele.
* [Finite histories](code/history.json) have a zero-based `start` state and terminal `panels` in population order. Each stage in `steps` supplies a square `base` transition matrix and a `fitness` matrix. Entry `[i,j]` in a state's optional `order` row requires destination `i` to have fitness at most that of `j`. The selected model uses the supplied fitnesses. With `--optimize`, the program also computes the sharp range of conditional means over admissible fitness rows. Enumeration of upper sets has exponential worst-case cost.
* [Independent loci](code/reversal.json) have initial sister frequency `x`, third-population frequency `z` (default one) and positive `fitness` entries in ancestral homozygote, heterozygote and derived homozygote order. A locus may override the common fitness. For direct categorical input supply a `trials` array with `abba` and `baba` probabilities per position.

## Scope

Sample one chromosome per population with an ancestral outgroup. The comparison accepts arbitrary joint laws of a finite panel. A finite reproductive history gives the response from fitnesses and base transition rows. Sharp bounds from fitness order require independent freedom to choose the fitness row at each stage and state, including zero fitness. Report conditional statistics only at positive observation probability.

Lean verifies the terminal comparison, the covariance recursion, the upper-set reduction and ratio maximum, sharp count bounds, chromosome coupling, short-panel signs, the linked diploid reversal, calibration and independent-locus identities. The paper explains how to encode reproductive histories, average the fixed-mask sign and obtain the minimum by negation. The joint panel law or transition rows are inputs.

A value of the statistic alone cannot identify a reproductive mechanism. Inference from estimated fitnesses or a fitted demographic history requires additional assumptions.
