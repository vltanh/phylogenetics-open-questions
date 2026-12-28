# Arbitrarily inaccurate limits of the geometric projection algorithm

**Question:** `nye2017.7`, Algorithm 3 of [Nye, Tang, Weyenberg and Yoshida (2017)](https://doi.org/10.1093/biomet/asx047).

**Partial result.** The proposed greedy geodesic update can converge from an entire interval of permitted perimeter starts to the wrong projection, with arbitrarily large error. This settles universal correctness negatively. Whether every run converges as a sequence remains open, so the original question stays **Partial** and its PR remains open.

For every real `R ≥ 2`, work in the three-page Euclidean open book. Let

- `v₀ = (horizontal 0, radius 1, page 0)`;
- `v₁ = (horizontal R, radius R², page 1)`;
- `v₂ = (horizontal R, radius R², page 2)`;
- target `z = (horizontal R, radius 2, page 0)`.

The exact projection onto the paper's **weighted Fréchet mean locus** is the spine point `(R,0)`, with squared distance **4**. The algorithm converges to `v₀`, with squared distance **R²+1**, from every point on the common initial stem of `v₀v₁` and `v₀v₂`. Its trajectory is explicit: the stem parameter at iteration `n` is `q₀/(n+1)`. Every finite iterate has squared error at least `R²+1` as well. At `v₀`, failure persists for every positive step size at most one.

The witness belongs to the precise mean locus, using weights `(0, 1/2, 1/2)`. The paper gives a five-leaf BHV realization using a common split and its three compatible resolutions. The standard BHV product/convexity identification is cited background; the Lean model formalizes the explicit open-book coordinates and actual geodesic rule.

## Files and verification status

- `docs/paper.tex`, `docs/paper.pdf`: proof, source question, scope and limitations.
- `lean/ProjectionFailure/Defs.lean`: distances, geodesics, mean locus and the exact Algorithm 3 selection/schedule.
- `lean/ProjectionFailure/Main.lean`: checked proofs for the coordinate model.
- `lean/palomar/ProjectionFailure/`: standalone Challenge with byte-for-byte copied definitions and only Mathlib imports, matching Solution, formalization metadata and Comparator configuration.
- `lean/scripts/Audit.lean`: original target axiom reports; `lean/scripts/FullAudit.lean`: enforcing audit of every library/Solution declaration, including private/generated helpers.
- `checks/verify.py`: exact rational checks of geodesics, spine crossings, strict candidate selection, trajectories, mean witnesses and challenge alignment.
- `checks/alignment.json`, `checks/verification.json`, `checks/REVIEW.md`: claim correspondence and actual checks performed.

All **15 unchanged Lean targets** pass the pinned build, exact-target axiom audit and Comparator using both NanoDa and Lean default kernels. The enforcing full audit checks 108 library/Solution declarations, including private/generated helpers, and allows only `propext`, `Quot.sound` and `Classical.choice`. All 30 original theorem/lemma signatures and mathematical definitions are preserved. The Challenge contains 15 intentional theorem holes. [Measured verification](checks/kernel-verification.json), [standalone package](SUBMISSION.md).

## Reproduce

From this directory:

```sh
python checks/verify.py
```

Build with Lean `v4.37.0-rc1` and the Mathlib revision in `lean/lake-manifest.json`.

```sh
cd lean
lake build
lake env lean scripts/FullAudit.lean
```

Run `lake env lake comparator --config=palomar/ProjectionFailure/comparator.json` from `lean/` in an environment with the configured NanoDa kernel available. Static metadata/source checks: `python3 checks/audit.py` with PyYAML/jsonschema. Verify the standalone bundle with `python3 checks/build_submission.py --check`.

Rebuild the paper with a standard TeX installation:

```sh
cd docs
latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex
```

## Novelty and remaining questions

The source already suspected local minima after empirical failures. This note establishes an exact counterexample, a positive-length interval of failing initializations, the exact global optimum, the full bad trajectory, and an unbounded approximation ratio. It does not claim to be the first observation of possible algorithmic failure. A focused primary-source search found no earlier proof of this family; an exhaustive priority audit remains to be done.

General convergence of the iterates, sufficient conditions for correct projection, and a replacement with useful global guarantees remain open. A multiple-start heuristic is not proved correct by this work.

Prepared with AI assistance. No author endorsement or independent human review is claimed.
