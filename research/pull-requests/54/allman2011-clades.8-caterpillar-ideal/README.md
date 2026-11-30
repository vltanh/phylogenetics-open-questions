# Complete clade-invariant ideals for two five-taxon species trees

**Candidate resolution of [question `allman2011-clades.8`](https://doi.org/10.1016/j.jtbi.2011.08.006), for the explicit MSC probability tables.**
The original question asks for the full clade-probability ideals of the five-taxon
caterpillar and pseudocaterpillar. The earlier draft settled the caterpillar and
refuted its proposed quadratic generation. This revision completes the
pseudocaterpillar by finding a global cubic polynomial inverse and **seven
ordinary ideal generators**. No saturation or exceptional parameter locus remains.

[Paper](docs/paper.pdf) · [LaTeX](docs/paper.tex) · [Verification record](docs/VERIFICATION.md)

## Results

| Shape | Complete ideal | Additional result |
| --- | --- | --- |
| `((((A,B),C),D),E)` | Affine reconstruction relations plus five quadratic and four cubic graph equations | Cubics are necessary: all linear and quadratic invariants together do not generate the ideal. |
| `(((A,B),(D,E)),C)` | Affine reconstruction relations plus seven pullbacks of graph equations; degrees `6,6,6,4,12,12,2` | All three survival parameters are polynomial functions of the clade probabilities, including equal cherry lengths. |

For the pseudocaterpillar, use the affine observable coordinates

```
u = x+y-3z       r = x-y         b = (x+y+4)z
e = xy-3z        f = (xy+5)z     d = (x-y)z
g = xyz³-18z     h = xz³         i = yz³         j = xyz⁶.
```

The new identity is

```
810 Z = (u+16)(u²-r²-4e) + 3f(u²+8u+12)
        - 3b(3b+eu+4e-3f+2u+4) - 3dr + 27(h+i-g).
```

Substitution gives `Z = z` identically, with
`x = (u+r+3Z)/2` and `y = (u-r+3Z)/2`. The coefficient of `g` in `Z` is
`-1/30`, so replacing `g` by `Z` is a polynomial automorphism. In those
coordinates the model is a graph over `(u,r,z)`, defined by five quadratic and
two quartic equations. A direct coordinate-residual argument proves ideal
completeness. Substituting the cubic back gives the displayed ordinary degree
bounds, with no Gröbner basis computation.

The full matrices, the inverse, and all seven equations are explicit in the
paper and in [PseudoDefs.lean](lean/CladeIdeal/PseudoDefs.lean).
The minimum possible generator degrees for the pseudocaterpillar are not claimed.

## Paper-to-Lean correspondence

The original caterpillar modules are retained unchanged from the earlier draft.
New results lie in namespace `CladeIdeal.Pseudo`.

| Paper | Lean declaration | Module |
| --- | --- | --- |
| Proposition 3.1: caterpillar affine section | `CladeIdeal.cladeParam_factor`, `coordinate_section` | `Model` |
| Lemma 3.2: kernel from coordinate residuals | `CladeIdeal.kernel_eq_of_coordinate_relations` | `Kernel` |
| Theorems 4.1–4.2: complete caterpillar ideals | `CladeIdeal.normal_kernel`, `full_clade_ideal` | `Normal`, `Main` |
| Theorem 5.1: caterpillar cubic necessity | `CladeIdeal.cubic_not_in_quadratic_ideal`, `clade_cubic_not_in_quadratic_ideal` | `Obstruction` |
| Proposition 6.1: pseudocaterpillar affine coordinates | `Pseudo.cladeParam_factor`, `coordinate_section` | `PseudoModel` |
| Theorem 6.2: global polynomial inverse | `Pseudo.inverse_z`, `inverse_x`, `inverse_y`, `clade_parameter_section` | `PseudoModel` |
| Lemma 7.1: polynomial automorphism | `Pseudo.chart_unchart`, `unchart_chart`, `normalParam_chart` | `PseudoModel` |
| Theorem 7.2: complete seven-generator ideal | `Pseudo.graph_kernel`, `normal_kernel` | `PseudoKernel` |
| Theorem 7.3: full clade ideal and prime property | `Pseudo.full_clade_ideal`, `full_ideal_prime` | `PseudoKernel` |
| Theorem 7.3: rational open-cube semantics | `Pseudo.admissible_invariant_iff` | `PseudoKernel` |

## Verification status

**The new pseudocaterpillar Lean sources are mathematically and source-reviewed,
uncompiled proof drafts.** No new Lean kernel check, executed axiom audit,
Comparator run, or NanoDa acceptance is claimed. The earlier caterpillar
verification remains documented in [PR #13](https://github.com/vltanh/phylogenetics-open-questions/pull/13).
Its proof modules have not been changed here. Proof libraries and Solution contain
no `sorry`, `admit`, or added axioms; intentional Challenge holes are separate.

Two independent exact coalescent calculations check every probability table:
rooted merger histories, and set partitions with a clade-event flag. The latter
uses a pure-death ODE rather than the former's partial fractions. The new
checker also verifies the affine section, cubic inverse, both chart
compositions, all ten residual-membership identities, seven generator
identities and 216 rational inverse roundtrips. Another agent independently
rechecked the pseudocaterpillar table and cubic identity.

The formal model is the **explicit rational polynomial table**. The standard
continuous-time MSC interpretation is cited background and independently
checked by the finite recursions; construction of the stochastic process is
outside Lean. Degree upper bounds are exact symbolic checks of the displayed
expressions. General branch-length identifiability for arbitrary species trees,
unknown topology, and inference from noisy gene trees remain outside this result.

## Reproduction

Python 3 with SymPy 1.14 and PyYAML:

```sh
python3 checks/verify.py
python3 checks/verify_pseudo.py
python3 lean/scripts/sync_challenge_defs.py --check
python3 checks/package.py --check
```

`checks/generate_pseudo.py` regenerates the pseudocaterpillar coordinate data,
theorem-free Lean table and manuscript table using rational arithmetic.
The independent verifier uses a different coalescent recursion.

The following Lean commands are supplied for later compilation and verification;
they were **not run for this revision**. Lean and Mathlib are pinned to
`v4.37.0-rc1`.

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/CladeIdeal/comparator.json
```

Run `pdflatex paper.tex` twice from `docs/` to build the manuscript.

## Palomar package

[`submission.zip`](submission.zip) contains the manuscript, all Lean sources,
exact checks, license and metadata. [`MANIFEST.sha256`](MANIFEST.sha256) records
source hashes; [`submission.zip.sha256`](submission.zip.sha256) records the
archive hash. Rebuild with `python3 checks/package.py`.

The project path is `lean/`. The independent Challenge imports only the two
shared theorem-free definition contracts. The Solution proves exactly the same
**13 target statements**; the metadata and Comparator configuration list them.
The package is prepared for submission review. Submission and acceptance are
not claimed, and compilation remains a required subsequent verification step.

## Provenance and license

The-Anh Vu-Le directed the work. OpenAI ChatGPT agents developed and reviewed
the mathematics, Lean drafts, exact computations and manuscript. The new
pseudocaterpillar argument extends the existing caterpillar package from PR #13;
[research notes](docs/pseudocaterpillar-notes.md) record the old obstruction and
how it was removed. No independent human review or original-author endorsement
is claimed. Apache-2.0, see [LICENSE](LICENSE).
