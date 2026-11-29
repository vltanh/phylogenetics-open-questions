# Fixed-star MST fitting and ultrametric optimization

**Question:** `leclerc1995.5`, the 1995 least-squares tree-metric fitting problem with a prescribed minimum spanning tree and fixed values on its edges.

**Result:** arbitrary ultrametric least-squares fitting reduces exactly to this problem with one additional taxon and a fixed equal-spoke star. The input is a strict metric, the star is its unique MST, every spoke is `3`, and every other input distance lies in `[4,5]`. The reduction handles every finite number of taxa and arbitrary nonnegative pair weights, including ordinary unweighted loss.

**Status:** mathematically/source-reviewed **Lean draft, uncompiled**. No kernel verification, axiom audit, Comparator pass, NanoDa replay, independent human review, or Palomar acceptance is claimed. The source has explicit proofs and no proof holes outside the independent Challenge.

## What the result says

Given a dissimilarity `d` and any positive upper bound `B` on its entries, add taxon `o` and set

- `D(o,i) = 3`;
- `D(i,j) = 4 + d(i,j)/B` for distinct old taxa;
- `D(i,i) = 0`.

A tree metric with these fixed spokes has this star as an MST exactly when its old-to-old restriction is an ultrametric with values in `[3,6]`. Fitting error on the fixed spokes is zero. Clipping the restriction to `[4,5]` preserves ultrametricity and cannot increase the fitting error. The exact reverse transform is

`u(i,j) = B * (clamp(t(i,j), 4, 5) - 4)`.

The optimum squared loss scales by `1/B²`, and every multiplicative approximation factor transfers unchanged. Thus even a uniquely specified star MST retains the entire ultrametric optimization problem. Classical continuous ultrametric hardness is cited background; the Lean target proves the full numerical reduction and recovery, **not an independently formalized NP-hardness theorem from SAT**. No new approximation-hardness threshold is asserted.

The MST is a tree on observed taxa. The phylogenetic tree realizing the fitted metric may have unobserved branching vertices and need not be a star. Fixing the MST is therefore different from fixing the realizing phylogenetic topology.

## Deliverables

- [Draft paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Definitions](lean/StarMST/Defs.lean) and [proof draft](lean/StarMST/Main.lean).
- [Independent Challenge](lean/palomar/StarMST/Challenge.lean), [Solution draft](lean/palomar/StarMST/Solution.lean), [Comparator configuration](lean/palomar/StarMST/comparator.json), and [submission metadata](lean/palomar/StarMST/formalization.yaml).
- [Exact reduction/recovery program](checks/reduction.py), [independent finite checks](checks/verify.py), and [verification record](VERIFICATION.json).
- [Source-access and prior-art record](SOURCES.md); [exact original catalogue row](question.json).

The 12 numbered paper results map to 17 independently stated Palomar targets. The shared definitions are copied verbatim into the Challenge under their original namespace, and Challenge/Solution signatures are checked textually. Compilation remains a separate outstanding step.

## Reproduce checks

```sh
python3 checks/verify.py
python3 lean/scripts/check_sources.py
```

The exact checks passed: 343 full four-point/boundary characterizations, 20,160 weighted inverse inequalities, 64 exhaustive finite-grid optimum comparisons, and 1,000 explicit spanning trees. They include 154 source and 315 target ultrametrics. These are boundary and implementation checks, not proofs for unrestricted size.

For a JSON distance matrix with entries written as integers or rational strings:

```sh
python3 checks/reduction.py input.json --bound 2
python3 checks/reduction.py fitted-target.json --recover --bound 2
```

The reduction program is not an optimizer. Recovery checks its input's exact star feasibility before returning a source ultrametric.

## Pending Lean and submission validation

The project is pinned to Lean `v4.37.0-rc1` and Mathlib revision `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, as in the reference package. These commands are supplied for later execution and **have not been run**:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/StarMST/comparator.json
```

The future project path is `leclerc1995.5-star-mst-ultrametric/lean`. The package is prepared for review and submission validation; no external registry submission was made.

## Remaining scope

The exact reduction answers the general optimization question in the hardness direction, subject to the cited classical complexity premise. It does not solve optimization for every prescribed MST by a new algorithm, settle bounded-degree/path-MST subclasses, or characterize all minimizers for an arbitrary prescribed MST. Original-source access and historical novelty have limits described in `SOURCES.md`. The catalogue should not mark this uncompiled draft as `Verified`.

## Credits and license

The-Anh Vu-Le directed the project. OpenAI's assistant developed the argument, wrote the draft Lean and manuscript, and checked the mathematics and source within the agent team. Apache-2.0, under the repository license.
