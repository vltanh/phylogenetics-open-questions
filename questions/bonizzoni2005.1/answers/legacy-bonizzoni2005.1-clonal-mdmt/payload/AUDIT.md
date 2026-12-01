# Research checkpoint and source audit

## Scope decision

`bonizzoni2005.1` asks for an efficient algorithm for MDMT when both the
species tree and the inclusion-preserving node map are unknown. It dates
from 2005. Exact-name searches of the original problem and later primary
papers did not identify a resolution of this exact convention.

The standard LCA-optimality shortcut was rejected: the source mapping DP
explicitly permits both child images to be strictly below their parent
inside the same species-child subtree. Under its equality-based event
predicate, that node costs zero. Later biologically constrained objectives
can classify it differently. Consequently MDP hardness cannot be imported
without a fresh reduction. The package supplies an explicit unbounded
separation, and an exact algorithm for an infinite restricted MDMT class.

## Model fidelity

- Input gene tree: rooted and binary, singleton spine species distinct, all
  clonal leaves carrying the one remaining species label.
- Target species tree: rooted and binary, with exactly the same label set,
  each target label occurring once; every topology is included in the lower bound.
- Weak maps preserve the ancestor relation. A gene leaf can map to any
  ancestor of its target species leaf. Internal descendant-label containment
  follows from these requirements.
- Cost: internal weight precisely when the node image equals at least one
  child image. No incomparable-child requirement is added.
- The formal weak model is normalized to leaf-preserving maps by a proved
  non-increasing-cost operation; leaf preservation is not silently assumed.
- Node images are actual binary paths in a primitive binary species tree.
  The path-capacity theorem is proved from its number of leaves.

The source's author-posted conference text uses inconsistent `L`/cluster
notation in its inclusion-preserving definition. We use the ancestry
interpretation realized by its recurrence and described in Wu–Zhang's
sections “Reconciliation between gene tree and species tree” and
“Inference of gene duplications.” The latter explicitly attributes the
equality-only cost to Bonizzoni et al. and gives an example explaining
why it differs from their own biological event count. This is affirmative
evidence for the intended convention. A stronger condition comparing **all** unrelated gene nodes by
inclusion of their species-label sets would be a different model: in
particular it could force equal images for all clonal nodes. No result here
is claimed for that stronger interpretation. Specialist review should
confirm the intended convention against the final journal version.

## Paper and Lean

The draft explicitly proves the primitive model-to-recurrence bridge,
the minimum over all species topologies, and attainment in an actual target
species tree. The LCA comparison uses longest common prefixes of labelled
leaf paths. All numbered results have an exact theorem mapping in the paper.

Arithmetic-operation accounting and the Python traceback are hand-audited.
The exact number of DP entries is a Lean target; execution time of Python
is not a formal target. The CLI serializes full paths, so printing time is
proportional to total output length. The mathematical algorithm can use
depths and parent pointers.

## Verification performed

1. Direct mathematical source review, including independent review by the
   coordinating agent of the path bound, clonal reduction, construction,
   perfect-tree formula, and height saturation.
2. Independent exhaustive fixed-target optimizer over every allowed child
   image pair, with weak leaves and all small binary species topologies.
3. Direct verification of every solver output's label images, actual target
   nodes, ancestor constraints and objective value.
4. Verbatim definition synchronization, exact theorem-header matching,
   placeholder scans and submission metadata checks.

The pinned build and Comparator accepted all 14 targets with Lean and
NanoDa. The library-target dependency audit found only the permitted standard
axioms. The archived original retains the earlier pre-compilation sources.

## What remains open

- Unrestricted MDMT polynomial-time solvability versus NP-hardness.
- More than one repeated species; singleton species interspersed away from
  the designated spine; several interacting clonal components.
- Other reconciliation event predicates, transfer, ILS, and ordinary
  duplication-loss costs. The current equality-based result does not
  imply those extensions.
- Literature priority, final-journal convention confirmation, external
  mathematical review, and machine checking of this proof draft.

The checkpoint is a proved-on-paper restricted-class algorithm and
characterization. It is not a claim that the 2005 open problem is closed.
