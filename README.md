# Counting compatible unrooted supertrees

For a profile of input trees, the program returns the exact number of displaying binary trees and the number containing each split. If one binary tree leaves out only five taxa, the program explores subsets of those five and clades of that tree. The supplied 74-taxon example has 51,835,141,215 distinct completions.

[Manuscript (PDF)](docs/paper.pdf) · [TeX](docs/paper.tex) · [Lean definitions](lean/BackboneCount/Defs.lean) · [Theorem statements](lean/BackboneCount/Results.lean) · [Palomar files](lean/palomar/BackboneCount)

## Question and attribution

The original question asks when given unrooted subtrees have exactly one parent. Under binary restriction, any unresolved parent would have multiple binary refinements. The published quartet characterization therefore applies to the full uniqueness question. The manuscript gives the reduction for input trees with different leaf sets. The catalogue IDs are sanderson2010.1 and steel1992.5. The new counting method complements the common-outgroup algorithm in PR 692. [Sanderson, McMahon and Steel, Context 1](https://doi.org/10.1186/1471-2148-10-155) · [Semple and Steel, Theorem 1.2](https://doi.org/10.1016/S0012-365X(01)00174-1) · [The quartet version, Theorem 3.2](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v15i1r103/pdf) · [PR 692](https://github.com/vltanh/phylogenetics-open-questions/pull/692)

The new algorithm computes exact counts and the strict consensus using a binary backbone, which can be chosen from the inputs. Its arithmetic work after filtering candidate clades grows as the number of backbone leaves times three to the number of missing leaves. Polytomies in the other inputs impose refinement constraints. The paper compares Gentrius and the published hardness result. [Gentrius](https://doi.org/10.1093/molbev/msae219) · [Quartet Challenge, Corollary 3.4](https://arxiv.org/abs/1101.2170)

## Reproduction

From the package directory, run:

    python checks/stand.py checks/example.json
    python checks/verify.py

The example has 13 solutions. Each taxon has an integer label starting at zero. Specify the anchor, its backbone as a rooted binary pair after deleting the anchor, and the additional edge splits on their own leaf sets. A flat postorder list supports deeply nested backbones. The program reports each split by the side away from the anchor. Unlisted splits have multiplicity zero.

The oracle enumerated every binary unrooted tree for each of 589 test profiles, comparing total and per-split counts. The 74-taxon count agreed with successive edge insertion, and a 1,101-taxon caterpillar passed a check of every split. The PDF was built with pdfLaTeX. Palomar static checks covered the metadata, source rules and agreement of target signatures.

## Lean scope

The four library targets each contain one unfinished proof. The Challenge also has four intentional placeholders. The manuscript explains the representation of graph trees by clades, the bit complexity and the correspondence to the executable. Lean elaboration, build, axiom audit, Comparator and Palomar preflight were deferred.

OpenAI Codex developed the algorithm, manuscript, program and draft formalization for the Formal Phylogenetics project. A second Codex agent reviewed the mathematical argument, source correspondence and code. The published characterization and hardness results belong to the authors cited above.
