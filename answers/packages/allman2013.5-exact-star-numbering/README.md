# Two-locus STAR-UPGMA: optimal numberings and a uniform accuracy improvement

This is a **Claimed** answer to catalogue question **`allman2013.5`**, which explicitly asks about improved inference for specific species trees and small samples. For four taxa and
exactly two independent, correctly observed rooted gene trees under the multispecies
coalescent, a fixed randomized node numbering improves exact topology accuracy.
The final tree method is **UPGMA with uniform choice among minimum cluster pairs at
each stage**.

Normalize the node numbers to `(1,a,0)`; standard STAR uses `a=1/2`. Choose `a=1/4`
with probability `1/3` and `a=3/4` with probability `2/3`, **once for the whole two-tree
data set**. The resulting procedure:

- strictly improves accuracy for every caterpillar species tree with positive internal
  branch lengths;
- preserves the probability of each balanced output topology on **every input pair**,
  even without a stochastic model;
- has the unique universally nonworsening weight within this fixed two-regime mixture
  class, whereas every alternative fixed numbering loses to standard STAR somewhere.

For `X=exp(-b1)` and `Y=exp(-b2)`, the caterpillar gain is

\[
\frac{XY}{81}\left[(1-X)(Y^3-3Y^2+3)
+Y(1-Y)\{6-X(Y^3+Y^2-Y+3)\}\right]>0.
\]

At `X=Y=1/2`, accuracy rises from `27785/62208` to `3529/7776`, an absolute gain of
`149/20736`. The manuscript also characterizes **all optimal numberings** throughout
the two-parameter quartet family. The gain does not extend automatically to larger
samples: at three loci on the balanced tree with `X=Y=1/2`, the same mixture loses
`3619/93312` accuracy relative to standard STAR.

## Deliverables and status

- [Draft paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex): four numbered
  theorems, proofs, and explicit finite certificates.
- [Lean proof sources](lean/ExactStar/Main.lean): actual finite trees, MRCA depths,
  UPGMA tie kernels, ancestral mergers, exact risk polynomials, and proofs of all
  numbered new results. **All 20 original targets compiled and accepted by Lean and NanoDa; 440 library declarations audited with standard axioms only.**
- [Theorem map](docs/THEOREM_MAP.md): correspondence to 20 independent Palomar targets.
- [Palomar package instructions](SUBMISSION.md) and [submission archive](submission.zip).
- [Exact checks](checks/verify.py), [static interface checks](checks/static_check.py),
  and [verification record](docs/VERIFICATION.md).
- [Source and scope audit](docs/SOURCES.md), [selection rationale](docs/SELECTION.md).

The pinned build, all 20 target axiom checks, NanoDa, Lean and the enforcing whole-library audit pass. All 68 original library theorem signatures and all shared definitions are preserved. The proof library and Solution contain no admitted proofs or custom axioms
in the static source scan. The Challenge deliberately contains 20 target placeholders.
The continuous-time MSC construction and the exponential waiting-time interpretation
are cited model background; the finite event experiment is represented directly.

Arbitrary taxon counts, larger sample sizes, Neighbor Joining and gene-tree estimation error remain extensions. The selected source question allows specific species trees and small samples, so these extensions do not prevent a Claimed answer. The separate tree-shape-bias question `allman2013.1` is unchanged.

## Runnable procedure

Python 3, standard library only:

```sh
python3 checks/star.py --shape caterpillar --X 1/2 --Y 1/2
python3 checks/star.py --shape balanced --X 1/2 --Y 1/2 --loci 3
python3 checks/verify.py
python3 checks/static_check.py
```

To apply the estimator to two trees, import `mixture_output` from `checks/star.py`:

```python
from checks.star import mixture_output

first = (((0, 1), 2), 3)
second = ((0, 2), (1, 3))
distribution = mixture_output(first, second)
print(distribution)  # Exact fractions, keyed by rooted nested-tuple topologies.
```

No branch parameters are needed by this procedure. Its output is the complete exact
distribution. To sample a single tree, select a numbering once, then run UPGMA with
uniform conditional tie choices at successive merges. The Python prototype is checked
independently against the mathematical kernels; it is not extracted verified code.

## Prior work and credit

[Allman, Degnan and Rhodes (2013)](https://doi.org/10.1089/cmb.2012.0101) introduced
generalized numberings and proved consistency. [Degnan (2013)](https://psb.stanford.edu/psb-online/proceedings/psb13/degnan.pdf)
studied finite-sample contrast efficiency with means, variances, and normal approximations.
The present contribution concerns exact **whole-topology** recovery, a uniform randomized
improvement, and complete two-locus optimality cells. The standard MSC law and consistency
results are not claimed as new.

The-Anh Vu-Le directed the research. OpenAI ChatGPT (GPT-6 Astra Pro) produced the
research and draft artifacts; separate parent and sibling agents reviewed the mathematics,
manuscript, and proof correspondence. No human peer review or original-author endorsement
is claimed. The structure follows `fischer2025-perfect.3-fixing-taxon-extremum`.

License: [Apache-2.0](LICENSE).
