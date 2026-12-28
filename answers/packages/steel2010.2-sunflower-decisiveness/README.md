# Exact random-tree decisiveness for sunflower taxon coverage

This draft addresses the sunflower subclass of catalogue question **`steel2010.2`**. Steel and Sanderson asked for probability bounds when more than two taxon sets must identify a uniformly random binary phylogenetic tree ([2010, Section 3.1](https://doi.org/10.1016/j.aml.2009.08.009)).

The result is an **exact probability and polynomial arithmetic algorithm** for any number of loci

\[
Y_i=C\cup A_i,\qquad |C|\ge3,
\]

with pairwise disjoint private sets `A_i`. No bound is imposed on the number or sizes of the private sets. The general question for arbitrary intersecting coverage remains open.

## Result

Put `E = 2|C| − 3`, `m_i = |A_i|`, `N = Σm_i`, and `d = min(E,N)`. Define `a(0,0)=1`, `a(0,b)=0` for `b>0`, `a(m+1,0)=0`, and

\[
a(m+1,b+1)=(2m+b+1)a(m,b+1)+a(m,b).
\]

With `A_m(z)=Σ_b a(m,b)z^b`, the exact probability is

\[
\frac{\sum_{B=0}^{d}(E)_{\underline B}[z^B]\prod_i A_{m_i}(z)}
     {\prod_{s=0}^{N-1}(E+2s)}.
\]

The numerator counts insertion histories in which no core edge acquires leaves from two different private sets. The published two-set criterion implies that this condition is equivalent to uniqueness of the full tree; the manuscript proves the deduction in both directions for arbitrarily many sets.

Truncated polynomial convolution evaluates the numerator and denominator in **`O(r + N·d)` integer arithmetic operations** and `O(d+1)` arithmetic workspace. Optional greatest-common-divisor reduction has its separate cost; the calculator also displays the reduced rational. This is not a unit-cost bit-complexity bound. The probability is positive exactly when at most `E` private sets are nonempty. For singleton private sets the numerator is simply the falling factorial `(E)_r`.

For an arbitrary cover with a common core, assigning every remaining taxon to one locus that contains it produces a reduced sunflower. Its exact probability is a lower bound for the original cover, because additional observations preserve identification.

## Paper and formal scope

- [Draft paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Theorem map](docs/theorem-map.md), including every numbered statement and the precise boundary of the formalization.
- [Verification record](docs/verification.md) and [research ledger](docs/research-ledger.md).

Rebuild the PDF with `python3 checks/build_paper.py` (requires pdfLaTeX).

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron.

The formal development proves cardinalities and identities for concrete finite insertion-history types. It also proves the many-group deduction from the explicitly stated two-group projection properties, and observation monotonicity. The paper's graph-to-history reconstruction and its use of the published two-tree theorem are explained separately; phylogenetic graphs and these published background facts are not formalized. The asymptotic operation count and Python implementation are also outside Lean. This boundary must accompany any claim about verification.

## Calculate and reproduce checks

Python 3 with its standard library is sufficient:

```sh
python3 checks/calculate.py --core 8 --petals 2 3 1 4
python3 checks/verify.py
python3 lean/scripts/generate_targets.py --check
python3 lean/scripts/sync_challenge_defs.py --check
python3 checks/source_audit.py
```

The example yields `1411696/500900325`, from numerator `52028056080` and denominator `18460681477875`. Supply at least one locus; a petal size of zero is allowed.

The independent checker computes actual restricted split sets and counts unique observation profiles, without using the occupancy formula to decide uniqueness. It agrees on 12 coverage profiles through eight taxa (74,880 tree enumerations). Raw urn enumeration covers 12 profiles and 5,118 assignments. Another 5,625 size profiles check range, capacity, and color-order symmetry; 39 coefficient profiles check two closed-form boundary values. These are finite corroboration, not a substitute for the unrestricted mathematical proof.

## Palomar submission package

The project path is `steel2010.2-sunflower-decisiveness/lean`. The layout follows `fischer2025-perfect.3-fixing-taxon-extremum`:

| Item | Path |
| --- | --- |
| Concrete definitions | `lean/Sunflower/Defs.lean` |
| Proof development | `lean/Sunflower/Main.lean` |
| Independent statement environment | `lean/palomar/Sunflower/Challenge.lean` |
| Identical statements with library proofs | `lean/palomar/Sunflower/Solution.lean` |
| Comparator configuration | `lean/palomar/Sunflower/comparator.json` |
| v0.4 metadata | `lean/palomar/Sunflower/formalization.yaml` |
| Toolchain and dependencies | `lean/lean-toolchain`, `lean/lake-manifest.json` |

The toolchain and Mathlib revisions appear in `lean/lean-toolchain` and `lean/lake-manifest.json`. The Challenge imports Mathlib and states the definitions independently. The Solution imports the library.

The comparison uses `checks/integration-evidence/comparator-both.json`.

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/Sunflower/comparator.json
```

The comparator command requires its executable and sandbox prerequisites. Metadata describes the source-review status and external mathematical inputs. No external submission has been made.

To create a deterministic source archive and SHA-256 manifest:

```sh
python3 checks/make_submission.py
```

The generated `submission.zip` contains the complete source package, paper PDF, and a manifest. It excludes itself, transient rendering files, caches, and build products.

The manuscript and source use the [Apache 2.0 license](LICENSE).
