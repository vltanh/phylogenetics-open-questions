# The limit of discrete coalescent distances

**Result status: Partial.** The natural discretization limit and sharp Euclidean bounds are established, but arbitrary-accuracy approximation of the original Euclidean metric remains open. See [STATUS.md](STATUS.md).

Research draft for **`collienne2021-discrete.5`**. This directory follows the layout of `fischer2025-perfect.3-fixing-taxon-extremum` and is a standalone submission package.

## Result

The natural unit-cost discretization converges to the **intrinsic L1 metric** on the same ranked time-tree chambers. The original published t-space metric uses L2 lengths. We identify the limit exactly, compute it in **O(n²) exact arithmetic operations**, and obtain sharp quantitative bounds for the original Euclidean problem.

Put `N = n − 1`. For strict positive integer clocks `q`, subtract the occupied-rank staircase: `σδ(q)j = δ(qj − j)`, using zero-based ranks. If `K` is the RNNI distance between the endpoint ranked topologies, then

\[
\delta\,d_{\mathrm{DCT}}(q,r)=d_1(\sigma_\delta q,\sigma_\delta r)+\delta K.
\]

For real clocks, choose `Qδ(u)j = floor(uj/δ) + j + 1`. The corrected grid score satisfies the sharp bound

\[
\left|\delta\bigl[d_{\mathrm{DCT}}(Q_\delta T,Q_\delta R)-K\bigr]-d_1(T,R)\right|
\le N\delta.
\]

The bound holds with tied endpoint times and for any ranked binary refinements. The coefficient `N` cannot be decreased. The exact L1 value also gives

\[
d_1/\sqrt N\le d_2\le d_1,
\]

with sharp dimension dependence. A returned chamber itinerary and exact rational squared chord lengths improve the upper bound. Computing a globally optimal Euclidean itinerary remains open.

## Deliverables

- [Draft paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Direct exact algorithm](checks/tspace_l1.py), [independent checks](checks/verify.py), and [recorded results](checks/verification.json).
- Eleven canonical Lean modules in `lean/TimeTreeLimit`, with 125 theorem targets.
- Standalone [Challenge](lean/palomar/TimeTreeLimit/Challenge.lean), [Solution](lean/palomar/TimeTreeLimit/Solution.lean), [comparator](lean/palomar/TimeTreeLimit/comparator.json), and [v0.4 metadata](lean/palomar/TimeTreeLimit/formalization.yaml).
- [Statement correspondence](THEOREM_MAP.md), [source and novelty audit](SOURCE_AUDIT.md), and [verification record](VERIFICATION.md).
- `palomar-submission.zip`, its SHA-256 digest, and a source-hash manifest.

## Use the algorithm

Leaves are integers `0,...,n−1`; an internal node is `(time, left, right)`. Use integers or `fractions.Fraction` for exact rational times. Zero internal edges and simultaneous times are accepted. Floats are rejected.

```python
import sys
from fractions import Fraction
sys.path.insert(0, "checks")
from tspace_l1 import solve, euclidean_certificate

T = (4, (1, 0, 1), 2)
R = (5, 0, (Fraction(3, 2), 1, 2))
answer = solve(T, R, witness=True, check=True)
assert answer.distance == Fraction(13, 2)
certificate = euclidean_certificate(T, R)
# Lower: (13/2)/sqrt(2).
# Upper: sqrt(13/2) + sqrt(49/4), certified by exact radicands.
```

Default `solve(..., check=False)` uses O(n²) arithmetic operations and O(n) working storage. Saving the move witness adds O(n²) output storage. Diagnostic `check=True` does extra work and is outside the stated operation count. The certificate evaluator also uses O(n²) arithmetic operations. These are arithmetic-operation bounds; the exact rational implementation has polynomial, rather than constant-word, bit complexity.

## Reproduce the supplied checks

From this directory:

```bash
python checks/verify.py
python lean/scripts/sync_submission.py --check
python checks/verify_metadata.py
python checks/build_submission.py --check
```

The mathematical implementation checks use only Python's standard library. Metadata validation additionally uses PyYAML and jsonschema. They do not invoke Lean.

## Formal status and source boundary

**Source-reviewed, uncompiled Lean draft.** Canonical modules and standalone Solution contain no proof holes or custom axioms. Challenge deliberately replaces every theorem proof with a placeholder. Source synchronization verifies all copied definitions, theorem signatures, and full proof replay. No Lean elaboration, kernel replay, runtime axiom audit, comparator run, or Palomar submission/acceptance is claimed.

The final metric theorem takes **the published integer FindPath+ shortestness for its fixed topology schedule** as an ordinary hypothesis. The new finite-walk transfer, integer Manhattan expansion, program limit, metric identification, centered rounding error, sharp examples, zero-face invariance, and norm comparison are supplied as proof scripts. The raw coalescent-chain/RNNI/chamber identifications are published background. Python extraction and asymptotic instruction accounting are prose arguments, not claimed kernel results.

The new algorithm adapts arrays and topology bookkeeping from the companion `collienne2021-discrete.2-compressed-distances` research draft. Its standalone engine is copied as `checks/reference_dct.py` solely for independent discrete comparisons, with attribution. The new question and result are distinct.
