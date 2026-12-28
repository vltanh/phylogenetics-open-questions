# Quartet weights from heterogeneous loci for circular split networks

[Manuscript](docs/paper.pdf) · [Lean statements](lean/palomar/QuartetCalibration/Challenge.lean) · [Proof map](docs/FORMALIZATION.md) · [Verification](VERIFICATION.md)

For heterogeneous Jukes–Cantor loci the mean internal length of each quartet resolution can be estimated without a supplied order or gene trees. Under a common circular order and a fixed distance cap, $M$ independent loci with logarithmically many sites each suffice for simultaneous error $O(M^{-1/2})$ at fixed confidence and taxon count. The bound transfers to every proposed internal split. Both rates are sharp over arbitrary finite mixtures, even on a single quartet topology. Pooled likelihood weighting can discard a true minority split. At a fixed order on at least five taxa, independent zero-fixing calibrations preserve every exact profile precisely when they use a common nonnegative scale on supported rows.

The target is mean internal path length, with zero contribution from a locus that lacks the resolution. Loci are independent draws from the same finite mixture, with independent sites conditional on the tree and its lengths. The distance cap is known. The guarantee concerns the weights supplied to QNet. It gives no guarantee for its greedy ordering under noise.

## Estimating weights

```sh
python3 -B checks/weights.py < checks/example.json
```

The [example](checks/example.json) gives a list of distinct taxon names and a list of independent loci. Each locus supplies an aligned DNA string per taxon in the same order. Use only A, C, G and T. Choose the input lengths, group count and cap independently of the observations. Set `cap` to a rational upper bound $q<1$ on the conditional expected mismatch multiplied by $4/3$ for every pair at every locus. Set `groups` to a positive odd integer at most the number of loci. Section 4 gives the design for a target confidence level.

The program takes consecutive groups of equal size and the same number of complete site blocks from each locus. It reports how much data it used. The optional `splits` field specifies one side per proposed nontrivial split. The output lists the quartet resolutions and candidate splits with exact rational estimates in decay units. Multiply by $3/4$ for expected substitutions per site. The example gives $44/81$ for $AB\mid CD$. It illustrates the mechanics with a small alignment.

Lean proves extraction, stability, split witnesses, pooled score inequalities, the block moments, mixture bias and median bounds, affine word matching, the log gap and the calibration classification. The paper derives the site and cut laws, the likelihood limit assumptions, the simultaneous bound, rate deductions and the test with observed lengths. The implementation is tested separately.
