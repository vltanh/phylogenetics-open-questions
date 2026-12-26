# When crossing splits improve an ordinary least-squares star fit

Research draft for `yang1994-statistical.3` (Yang, 1994). This package addresses the catalogue's unrestricted-taxon **ordinary least-squares (OLS)** reading. The broader comparison with likelihood, weighted least squares, and statistical test calibration remains open here.

## Results

For crossing splits, let `x,y,z,w` be the four positive intersection-cell sizes and `n=x+y+z+w`. After fitting pendant edges, their inner product is

\[
G=\frac{2[(xw-yz)^2-xw(x+w-1)-yz(y+z-1)]}{(n-1)(n-2)}.
\]

This gives a complete sign classifier for **every crossing profile**. A positive score is possible exactly when

\[
(xw-yz)^2>xw(x+w-1)+yz(y+z-1).
\]

- No crossing split pair has positive score on at most seven taxa. The profile `(1,3,3,1)` on eight taxa has score `6/7`.
- For every `n ≥ 8`, the profile `(1,3,n−5,1)` has positive score `12(n−5)(n−7)/((n−1)(n−2))`.
- A fully resolved eight-taxon family has **strictly positive edge lengths and no shared internal split**. For `0 < ε ≤ 1/16`, its wrong tree beats every star by at least `5/112` in OLS residual sum of squares.
- A general finite-cone criterion gives an exact certificate: a fitted star is optimal on a proposed topology precisely when every proposed edge has nonpositive residual score, provided the fitted star has nonnegative pendant lengths. The command-line prototype returns either that certificate or an explicit improving edge.

Eight is the sharp threshold for **crossing split scores**, not a minimum order for every kind of wrong-tree improvement. Shared or compatible nonshared splits are different cases. Global OLS consistency is not contradicted: the true tree fits its own exact distances with zero error.

## Prior work and status

Positive expected lengths for incorrect edges were already exhibited by Sitnikova, Rzhetsky and Nei (1995, pp. 320–321). Their conjecture that every wrong bifurcating tree has at least one negative *unconstrained* OLS internal estimate is a different assertion and is not refuted here. The contribution claimed for review is the complete crossing-profile classifier, its sharp threshold, and the explicit positive-metric certificate; novelty is not certified.

The source paper's public abstract and the catalogue were checked. The full text of Yang's p. 340 could not be retrieved during this pass. The 1995 paper was read directly; [LITERATURE.md](LITERATURE.md) records the source boundaries.

**Lean is a source-reviewed draft, not a kernel-verified development.** No Lean build, axiom audit, or Comparator execution was run, as compilation was not requested. Implementation and Solution sources contain no admitted proofs or custom axioms. Challenge placeholders are intentional. Exact rational checks and generated-definition/signature synchronization passed. Metadata marks all targets `draft-uncompiled`.

## Files

- [docs/paper.pdf](docs/paper.pdf), [docs/paper.tex](docs/paper.tex): manuscript with full mathematical proofs and scope qualifications.
- [lean/StarLS](lean/StarLS): concrete metric trees, general cone theorem, grouped split geometry, and exact score certificate.
- [lean/palomar/StarLS](lean/palomar/StarLS): independent Challenge, matching Solution, Comparator configuration, v0.4 metadata.
- [THEOREMS.md](THEOREMS.md): result-by-result paper alignment.
- [VERIFICATION.md](VERIFICATION.md): exact checks, independent source review, and remaining verification steps.
- [checks/star_certificate.py](checks/star_certificate.py): exact-rational certificate tool.
- [checks/verify.py](checks/verify.py): independent checks on actual graph distances, all 1,820 crossing profiles through 16 taxa, and the all-order family through 100 taxa.
- `submission.zip`: portable submission input package. Verification remains pending; no registry submission was made.

## Reproduce

```sh
python3 checks/verify.py
python3 checks/star_certificate.py checks/example.json
python3 lean/scripts/sync_submission.py --check
python3 checks/package.py --check
cd docs
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

The following verification commands are supplied for a later compilation pass; they have not been executed:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/StarLS/comparator.json
```

Lean and Mathlib are pinned to `v4.37.0-rc1`; the lock file pins Mathlib to `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The Palomar project path is `yang1994-statistical.3-star-ls-obstruction/lean`.

## Credits and license

The-Anh Vu-Le directed the research. OpenAI GPT-6 research agents developed the arguments, checked the source literature, and drafted the code and manuscript. No independent human review is claimed. Apache-2.0; see [LICENSE](LICENSE).
