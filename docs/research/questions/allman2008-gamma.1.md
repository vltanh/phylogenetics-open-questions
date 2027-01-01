# Are the invariant fraction and gamma shape distinguishable?

[Allman, Ané and Rhodes](https://doi.org/10.1239/aap/1208358894) asked for identifiability of the tree and all numerical parameters in a stationary reversible model with gamma rates and an invariant class. [Chai and Housworth](https://doi.org/10.1093/sysbio/syr023) gave a generic result from pair tables. Four taxa suffice even for repeated eigenvalues and equidistant trees.

Each pair gives a value of the rate transform. Higher moments give values at sums of branch lengths. The sums satisfy addition or increment identities that a competing rate law cannot preserve. The argument allows any finite alphabet with at least three states. The invariant class and the variable class share their stationary composition, except in the equal-input result where they may differ.

A binary-state quartet can fail. Even with more states, distinct parameter choices on equidistant stars can agree on all triple distributions. These obstructions concern uniform recovery. They allow generic identifiability from less data.

[Paper](../../../answers/packages/allman2008-gamma.1-f81-gamma-invariant/docs/paper.pdf) · [Source and checks](../../../answers/packages/allman2008-gamma.1-f81-gamma-invariant/README.md) · [Source audit](../../../answers/packages/allman2008-gamma.1-f81-gamma-invariant/SOURCE_AUDIT.md) · [Lean statements](../../../answers/packages/allman2008-gamma.1-f81-gamma-invariant/CLAIM_MAP.md)

The [standalone package](https://github.com/vltanh/phylogenetics-open-questions/tree/1a5f8b502f63f1e00d194a3913f371432c18455b) has project path `lean`. The [comparator](https://github.com/vltanh/phylogenetics-open-questions/blob/1a5f8b502f63f1e00d194a3913f371432c18455b/lean/palomar/ReversibleGamma/comparator.json) sits beside its Challenge, Solution and formalization metadata.
