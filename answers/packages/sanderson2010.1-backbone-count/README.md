# Counting compatible unrooted supertrees

A binary backbone missing (w) taxa gives a state space indexed by its clades and subsets of the missing taxa. The inside pass counts distinct displaying binary trees. The outside pass gives the number containing each split. The additional input trees may impose refinement constraints on different leaf sets.

[Manuscript](docs/paper.pdf) · [TeX source](docs/paper.tex) · [Lean proofs](lean/BackboneCount/Results.lean)

## Reproduction

```sh
python checks/stand.py checks/example.json
python checks/verify.py
```

The input gives the number of taxa, the anchor label, the backbone as a rooted binary pair after removal of the anchor, and the additional partial splits. Taxon labels start at zero. A flat postorder representation supports deep backbones. Each reported split is oriented away from the anchor. Omitted splits have multiplicity zero.

The exact oracle inserts leaves on graph edges and compares both the stand count and every split multiplicity. The check includes inconsistent profiles, partial splits that omit the anchor, unrestricted insertion into a nearly complete backbone, and a deep caterpillar.

## Lean scope

The Lean project proves that displaying a partial split makes every clade admissible in a laminar hierarchy. It also bounds the number of candidate clades by \(2m2^w\) for a backbone with \(m\) non-anchor leaves. The display converse, child-division bound and counting interpretations of the inside and outside recurrences are in the manuscript.

```sh
cd lean
lake build
lake env lean scripts/Audit.lean
```

The general uniqueness criterion is due to Semple and Steel. The quartet specialization uses distinguished interior edges and a unique minimal restricted chordal completion. [Partial-partition theorem](https://doi.org/10.1016/S0012-365X(01)00174-1) · [Quartet specialization](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v15i1r103/pdf)
