# Network inference from underestimated gene-tree dates

The [paper](docs/paper.pdf) addresses `wen2016.5` from the [discussion by Wen, Yu and Nakhleh](https://doi.org/10.1371/journal.pgen.1006006). The result is **Claimed** under a calibrated error model. An unknown systematic compression shortens every positive age. A geometric number of known time steps is then lost across the whole locus, clipping any negative readings to zero. The frequency of zero reports helps estimate the loss rate.

* The whole-genealogy likelihood integrates unknown coalescence times inside the intervals compatible with an estimated tree. A bound controls truncation of the finite-prior posterior.
* The moment procedure gives simultaneous confidence sets from estimated pair ages. Under the specified coalescent pair laws with repeated samples, a hybridization network on three species is identifiable, including the hybrid label, root, parental and hybridization dates, inheritance probability, compression and loss rate.
* The consistency theorem covers compact interior candidate sets at a known pair clock. An explicit counterexample shows why arbitrary unknown date bias cannot be corrected universally.

## Estimated pair ages

Run `python3 -B checks/infer.py input.json` on one JSON object. Each row contains unrounded reported coalescence ages in order `BC, CA, AB, AA, BB, CC`. The first sample per species gives the between-species pairs. Each within-species pair uses its first and second samples. A row is one locus. The step is the known loss increment in coalescent units.

```json
{"step":0.6,"ages":[[0,0.7,0.7,0,0.2,0.3],[0.5,0.5,0.4,0.2,0,0.1]],"candidates":[{"hybrid":1,"root":2.4,"left":0.6,"right":0.9,"join":0.2,"share":0.48,"compression":0.72}]}
```

Alternatively, use `trees` with nested `[age,left,right]` nodes. Zero lengths are allowed.

```json
{"step":0.6,"trees":[[1.1,[0.5,[0,"A0","A1"],[0.2,"B0","B1"]],[0.3,"C0","C1"]]]}
```

Species A, B, C have codes 0, 1, 2. For hybrid code `h`, the left species is `(h+2) % 3` and the right species is `(h+1) % 3`. The inheritance probability `share` belongs to the left side. The output gives the raw and once-shifted test means, the radius and admissible loss-rate interval for each supplied candidate. The interval is intersected with the open unit interval. A null interval excludes that candidate. The optional `alpha` defaults to 0.05. Point inversion returns a diagnostic or a reason it is unavailable. Small examples illustrate the format and need not admit a meaningful point estimate.

## Whole trees on a time grid

The [epoch evaluator](checks/whole.py) uses units of log 2 for network ages and a loss step of one grid unit. Compression is the reciprocal of `divisor`. A positive report is rounded up to its grid bin, and zero is its own category. Use `"*"` at an internal node for an unrestricted age or `">"` with the `overflow` argument for an age above that bin. Topology and bin probabilities use exact rational arithmetic.

```python
import sys
sys.path.insert(0, "checks")
from whole import probability

params = dict(hybrid=0, root=5, left=3, right=4, join=1, share="3/5", divisor=2)
tree = (0, (0, "A0", "B0"), "C0")
tips = ("A0", "B0", "C0")
assert probability(tree, tips, k=0, **params) == 0
assert probability(tree, tips, k=3, **params) > 0
```

The function `truncate` in the same module returns posterior masses and an error bound from the partial evidence. The [tests](checks/verify.py) contain the paper's examples.

## Verification and scope

[Scope](docs/REPORT.md) · [Paper source](docs/paper.tex) · [Proof map](docs/FORMALIZATION.md) · [Lean](LEAN.md) · [Checks](docs/VERIFICATION.md) · [Credits](docs/CREDITS.md)

```sh
python3 -B checks/verify.py
python3 -B checks/catalogue.py
cd lean
lake build
lake env lean -DwarningAsError=true scripts/Audit.lean
cd ..
python3 -B checks/comparator.py
```

The [Comparator configuration](lean/palomar/CalibratedDates/comparator.json) specifies the proof targets. The [formalization metadata](lean/palomar/CalibratedDates/formalization.yaml) lists their manuscript locations and scope.
