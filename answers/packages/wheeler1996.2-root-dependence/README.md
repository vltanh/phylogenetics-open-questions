# Root dependence with unique tracebacks in optimization alignment

For `wheeler1996.2`, the three words `GAACC`, `GCCCCGGA`, and `CGACAAA` have exactly one optimal alignment traceback at each merge of every rooting. Their rooted down-pass costs are 9, 8, and 8. In the smaller witness `A`, `ACC`, and `GGA`, retaining every local ancestral word leaves scores of 5, 4, and 4. The expensive root would need a strictly suboptimal first-merge word to reach the global score 4.

For a three-leaf tree, the best score over all optimal traces equals the first pair’s distance plus the third word’s distance to that pair’s metric interval. A cubic dynamic program computes this score without listing all optimal traces. For equal-length data, the strict gap-cost bound in the paper forces the original down-pass to use Fitch parsimony on the input coordinates, which is root-invariant.

- [Paper PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Source comparison](docs/sources.md) and [credits](docs/CREDITS.md)
- [Exact checker](checks/verify.py)
- [Lean draft](lean/RootDependence/Core.lean) and [pinned standalone Palomar archive](palomar-source.zip)

Run `python checks/verify.py` with Python 3.10 or newer. It checks both fixtures, 1,849 profile pairs, 49 metric intervals, 343 three-word instances, 1,364 gap-bound pairs, and 15 threshold cases. Eleven Lean proofs remain unfinished. Lean and Comparator were deferred.
