# Review of dynamic conditional likelihood caching

## Sources and scope

[Bryant, Scornavacca and Swofford, arXiv v1](https://arxiv.org/pdf/2601.19064v1), Section 3.1, Equations (9) and (10), define a clade likelihood vector and a segment likelihood matrix. The segment retains the bud state and treats its contribution jointly with the observed tips, conditional on the upstream state. Section 3.5 refreshes factors on a fixed decomposition. Section 5 asks whether a topology edit can update that decomposition and the cached partial likelihoods in practice.

[Alstrup, Holm, de Lichtenberg and Thorup](https://doi.org/10.1145/1103963.1103966), Theorem 2.1 and Section 6, bound the number of top-tree cluster creations and joins per edit. Section 2.1 requires resetting clusters whose edge sets or boundaries change. [Sleator and Tarjan, Section 6](https://doi.org/10.1145/3828.3835) give the amortized splay implementation for rooted link-cut operations.

[Acar et al., Section 4](https://proceedings.neurips.cc/paper_files/paper/2007/file/8757150decbd89b0f5442ca3db4d0e0e-Paper.pdf) maintain sum-product caches through factor and edge changes in expected logarithmic time for fixed factor-tree degree and state space. [Sümer et al., Equation (2) and Theorems 5, 9 and 10](https://jmlr.org/papers/volume12/sumer11a/sumer11a.pdf) give deterministic structural updates and the bound used by the width-one specialization. Subdividing each phylogenetic edge separates the unary and transition factors. Each variable's bags form a connected star in this elimination tree. For a supplied cut or link, disabling or enabling the transition factor on its subdivision vertex keeps the intermediate width at most one. An elimination-tree root cluster with no remaining variables is the unnormalized likelihood. The published result supplies the same asymptotic arithmetic bound for supplied edits. The draft gives a direct LvD boundary representation on top trees and a separate rooted splay implementation.

## Mathematical and executable checks

A unique pendant factor owns each unary observation or root-prior contribution. A valid cluster join has one shared boundary vertex, so its union of boundary states uses at most three coordinates. Fixing retained states makes the internal states of the children independent in the product. The sum over eliminated boundary states gives the parent table. The structural update theorem and the number of enumerated assignments yield the worst-case arithmetic bound.

For the rooted prototype, virtual children contribute conditional vectors under their represented child identities. Each preferred path stores a product of edge transition matrices decorated by the corresponding unary and virtual-child factors. Exposing the path to the edited vertex keeps affected ancestors on that path. A splice switches each departing or arriving child's contribution between the product and the virtual table. Neither operation needs to divide by a child contribution. A root-preserving move needs a constant number of supplied edits when all remaining factors are unchanged.

The exact [checks](../checks/verify.py) compare with fresh pruning, exhaustive state sums, and independent cluster contractions. They exercise zero observations, nonuniform root priors, factor changes, accepted NNI and SPR, and intermediate forests. The [example](../examples/nni.py) applies and reverses an NNI. The [structural counts](../checks/results.json) measure matrix products, refreshes and path lengths. Comparative running time and numerical scaling on alignment workloads remain open.

## Lean scope

[Verified.lean](../lean/DynamicLikelihood/Verified.lean) checks pendant-factor marginalization, contractions with retained and eliminated boundary states, assignment count per join, and the sum of per-join work bounds. It also proves the ordering and recurrence of preferred-path products, the equality when a preferred child becomes virtual, aggregation of the root prior, and suppression of an unobserved vertex. The externally sourced top-tree and splay bounds and the correctness of the Python data structure are outside the formal model.

The [frozen source](https://github.com/vltanh/phylogenetics-open-questions/tree/4b979f353cee124c2398aedd987cffe9bffb80c7/answers/packages/lvd.7-dynamic-likelihood) contains the original archive and Lean draft. Its build fails on the reserved identifier `local` and has unfinished proofs. The [kernel audit](../lean/scripts/Audit.lean) covers the declarations in this package.
