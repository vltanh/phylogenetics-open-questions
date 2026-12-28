# fischer2025-perfect.1 · Polynomial certificates for unrooted phylogenetic decisiveness

A window of at most *w* taxa forces a quartet when every coloring that makes the quartet rainbow already makes a covered quartet in the window rainbow. Add the forced quartets and repeat. Completion certifies that the locus taxon sets identify every unrooted binary tree on the full taxon set.

The resulting sufficient tests are polynomial-time recognizable for each fixed width. Width five is precisely Fischer and Pott’s fixing-taxon traceability (FTT). Widths six, seven and eight recognize successively more decisive families. All three strict separations persist at every larger ground-set size by duplicating taxa. On six labelled taxa, 3,424 of 32,768 quartet families are decisive and FTT certifies 2,932. Width six recognizes the other 492. Width equal to the number of taxa is exact in general.

- [Paper (PDF)](paper.pdf) and [LaTeX source](paper.tex) contain definitions, the polynomial bound, proofs, separating families, the six-taxon census, and prior work.
- [LocalCertificate.lean](LocalCertificate.lean) proves that each pass preserves global admissible colorings. It proves stability of the finite closure, monotonicity in width, equivalence with the four-way property at full width, the exact width-five fixing rule, and commutation of passes and closure with surjective duplication of taxa. It also connects the deficit representation to an arbitrary given family of locus taxon sets.
- [LocalExamples.lean](LocalExamples.lean) proves in the Lean kernel that the six-taxon pentagon example fails width five and passes width six.
- [verify.py](verify.py) implements the recognizer, independently checks all three separating families using each candidate quartet’s anchored colorings, verifies their one-copy lifts, and checks the complete six-taxon census.

The interpretation of the four-way partition property as unique reconstruction of all binary trees uses Steel and Sanderson’s published characterization. The seven- and eight-taxon examples and the census are finite computations in Python. The runtime bound is proved in the paper. The results establish three strict adjacent inclusions; strictness of all subsequent adjacent inclusions is open in this analysis. [Steel and Sanderson](https://doi.org/10.1016/j.aml.2009.08.009) · [Fischer and Pott’s source question](https://doi.org/10.1007/s11538-025-01457-7)

## Reproduce

From this directory run

```sh
lake exe cache get
lake build
python3 verify.py
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
```

The Lake manifest pins mathlib for Lean 4.37.0-rc1. The Python checker uses the standard library. To check a taxon coverage pattern with consecutive integer labels, expand the locus sets and request the closure at the chosen width.

```python
from math import comb
from verify import covered_quartets, local_closure, pentagon

loci = pentagon()                 # each of these ten four-sets is a locus
covered = covered_quartets(loci)
assert len(local_closure(6, covered, width=5)) == 10
assert len(local_closure(6, covered, width=6)) == comb(6, 4)
```
