# Research and prior-work log

## Selection

The task requested older untouched parsimony questions, one question directory per PR, with a paper and matching Lean/Palomar package. This package addresses `fischer2009.1`, a 2009 problem in the catalogue's gene-tree/parsimony family. The primary source is Fischer–Thatte, *Maximum parsimony on subsets of taxa*, DOI [10.1016/j.jtbi.2009.06.010](https://doi.org/10.1016/j.jtbi.2009.06.010); the complete [arXiv version](https://arxiv.org/pdf/0809.3653) was read, especially its binary-model definition and Discussion (preprint pp. 10–11).

## Established

1. A signed affine coefficient exactly decides the effect of every individual edge at all finite sizes; it is independent of the current value of that edge.
2. A cached postorder and adjoint preorder compute all coefficients with linear arithmetic work and numerical storage.
3. Root adjacency is exactly the topological condition for universal adverse response to pendant lengthening.
4. Every deeper marked tip admits both effects on its exact prescribed topology, including all side subtree shapes and left/right orientations. The boundary coefficient magnitude is `2^(-(d+1))`, and interior existence is proved by an epsilon-delta argument that preserves the one-edge comparison.

## Prior results not claimed anew

- Fischer–Thatte's three-outcome recursion and two-state model, DOI above.
- Zhang, Shen, Yang, Li (2010), [10.1007/s11538-010-9505-8](https://doi.org/10.1007/s11538-010-9505-8), recurrences and ultrametric accuracy.
- Yang, Li, Dong, Grünewald (2011), [10.1186/1471-2105-12-18](https://doi.org/10.1186/1471-2105-12-18), arbitrary-state probability recursions and special topology asymptotics.
- Li, Ma, Zhang (2010), [10.1371/journal.pone.0008985](https://doi.org/10.1371/journal.pone.0008985), taxon-removal nonmonotonicity and selection heuristics.
- The repository's `herbst2019.1-fitch-depth-discounts`, `herbst2019.2-fitch-ancestral-reconstruction`, and `steel1995.1-fitch-minimum-support` were screened and excluded as research targets. The three-leaf identity used as an illustration is already implicit in the existing Herbst package's general tripod formula. The present results concern varying a fixed pendant parameter, not its depth-discount, clock-dominance, or taxon-removal problems.
- Reverse-mode differentiation of an arithmetic circuit is standard. We claim the explicit finite-change Fitch certificate and classification, not reverse-mode differentiation as a new general technique.

## Routes stopped or deferred

- **Farris1970.2:** an MST-based clustering/parsimony route was screened first and stopped as overlapping published work. Oggier–Datta, *On parsimony and clustering* (2023), [paper](https://pmc.ncbi.nlm.nih.gov/articles/PMC10280621/), explicitly constructs a cladogram with parsimony equal to an MST weight and contrasts single linkage. No new result or closure is claimed for Farris.
- **All alphabets:** the broad question suggests an extension. The binary all-topology theorem is complete; no multistate classification is claimed, and the first-pass all-state extension is deferred.
- **Optimal pruning and clock-preserving variation:** remain outside this result. A one-edge perturbation of a clock tree usually breaks the clock, so no clock-constrained monotonicity conclusion is made.
- **Novelty:** targeted primary-source searches for pendant monotonicity, lengthening, root accuracy, and the exact 2009 source found no all-marked-topology classification. This is not an exhaustive historical priority certification.

## Validation boundary

Independent exact enumeration computes full joint vertex-state probabilities and literal Fitch sets, separately from the profile solver. Source synchronization checks definitions and all 18 submission signatures; metadata validates against the official v0.4 schema. Lean elaboration, compilation, kernel checks, axiom audits, Comparator and NanoDa remain unrun as requested. No external submission was made.

## Subsequent executed verification

The original pinned build, all18 targets, exhaustive1006-declaration audit and actual con-ron/NanoDa/Lean replay now pass. The earlier uncompiled statements above record the original source-review stage. Current evidence, source fidelity and formal boundaries are in docs/AUDIT.md. The question remains Partial.
