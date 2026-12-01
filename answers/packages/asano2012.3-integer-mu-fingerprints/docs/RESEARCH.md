# Selection, prior work and scope

Research screen: 29 November 2026. Catalogue base: `0960bcc7ac47dc7e28b8be676aaefecac5665507`. The project follows the reference layout `fischer2025-perfect.3-fixing-taxon-extremum`; that layout is not mathematical prior work for the present result.

## Selected question

Asano et al., *Faster computation of the Robinson–Foulds distance between phylogenetic networks*, Information Sciences 197 (2012), 77–90, ask in their final remarks whether their approach extends to tripartition distance or μ-distance. This is `asano2012.3` in the catalogue.

Primary source: [author PDF](https://www.df.lth.se/~jj/Publications/RF_phylogenetic_netw8_IS_2012.pdf), [DOI](https://doi.org/10.1016/j.ins.2012.01.038). The paper proposes hashing for the adjacent RF question; hashing itself is therefore not presented here as an unforeseen new idea.

The present result addresses the **μ-distance component only**. It computes a probabilistic exact value with one-sided error from actual network edges. It avoids full μ-vectors in the implementation, retains repeated vectors as multiplicities, and treats arbitrary path counts with exact integer arithmetic. It permits repeated/internal marks to establish a graph-wide result beyond the original leaf-only setting.

## Excluded alternatives

| Question | Established information | Decision |
| --- | --- | --- |
| `asano2012.6`, minimum spread | The authors' [October 2012 discussion](https://phylonetworks.blogspot.com/2012/10/an-open-question-about-computational.html) records independent observations by Sylvain Guillemot and Philippe Gambette that the k-Consecutive Ones problem gives NP-hardness. | Excluded: the intended hardness direction had already been worked on. |
| `asano2012.2`, faster RF comparison | Existing repository [PR #10](https://github.com/vltanh/phylogenetics-open-questions/pull/10) develops certified interval fingerprints with rectangle counting. | Excluded after PR audit; no repackaging or duplicate extension. |
| `asano2012.3`, tripartition part | The current additive path-count method does not directly recover strict/non-strict descendant partitions. | Left open; no promise of a general tripartition algorithm. |

## Mathematical antecedents

1. G. Cardona, F. Rosselló and G. Valiente, *Comparison of tree-child phylogenetic networks*, IEEE/ACM TCBB 6(4) (2009), 552–569, [DOI](https://doi.org/10.1109/TCBB.2007.70270), [author preprint](https://arxiv.org/abs/0708.3499). This supplies the path-multiplicity representation, multiset μ-distance and the familiar additive recurrence. The current paper does not claim these as new.
2. J. L. Carter and M. N. Wegman, *Universal classes of hash functions*, JCSS 18(2) (1979), 143–154, [DOI](https://doi.org/10.1016/0022-0000(79)90044-8). Linear hashing, collision estimates and independent repetition are classical. The present proof uses exact integers so it requires no nonvanishing coefficient modulo a chosen prime.
3. T. Fuentes, V. Moulton, K. T. Huber and J. C. Pons, *Characterization of tree-child networks in terms of mu vectors*, [arXiv:2609.25177](https://arxiv.org/abs/2609.25177), 21 September 2026. The retrieved primary arXiv abstract describes recognition and reconstruction from vectorial compatibility conditions. Its full text was not retrieved in this screen; the abstract does not establish that the present fingerprint algorithm was previously given. No priority conclusion is drawn from that limited check.

Targeted searches included `"mu-distance" hash`, `"μ-distance" algorithm random`, and `"phylogenetic networks" "path multiplicity" hash`, plus the original Asano question and later μ-representation work. The author paper, arXiv records and primary publisher records were preferred. Software descriptions of explicit μ-vectors are useful context, not a proof of novelty. No claim is made about an exact correspondence with extended μ-distances for orchard networks; the result here is the explicitly defined marked-path multiset distance.

## What has been established

* A scalar graph recurrence equals a random integer linear form of **actual path cardinalities**, with one addition charged per edge.
* Every unequal pair of vectors collides on at most a `1/Q` fraction of all weight samples; t independent samples reduce the bound to `1/Q^t`.
* A union bound over the observed graph vertices yields failure probability at most `binomial(M,2)/Q^t`.
* Every fingerprint map contracts multiset symmetric difference; an injective map on observed support preserves it; retained extra coordinates improve the deterministic lower bound.
* Scalar values are at most `(Q−1)P`, where P is computed by the all-one sweep, and at most `(Q−1)2^i` at vertex i.
* A runnable algorithm and independent finite exhaustive checks accompany the mathematical and Lean proof drafts.

These statements strengthen a simple fingerprint heuristic into a precise graph algorithm with explicit failure and magnitude bounds. They do not establish historical priority, a uniform speedup in every bit-complexity regime, deterministic certification of a particular run, or μ-injectivity for a new class of networks.

## Remaining directions

The strongest next step is an inexpensive exact verifier for matched fingerprint classes. That would support Las Vegas comparison without building every full μ-vector. A deterministic exact algorithm with the same practical costs, an equally efficient tripartition algorithm, and parameterized bit costs tailored to reticulation structure remain separate questions. They are not hidden hypotheses of the current results.

## Strengthening in the existing PR

The original integer algorithm is retained. A second method now chooses fresh small primes, proves the bad-prime contribution from actual path-count bounds, and obtains logarithmic-size scalars with failure at most `binomial(M,2)/2^t`. It uses a fully specified equal-fiber finite probability space, rather than assuming a collision oracle. A first quadratic prime supply was strengthened to `64(M+1)bit_length(M+1)` using Mathlib's elementary Chebyshev inequality; actual finite pool existence and binary-length instantiation are included. This makes uncached sieve preprocessing quasilinear under the stated indexed model.

Primary formal source: [pinned Mathlib Chebyshev module](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/NumberTheory/Chebyshev.lean), theorem `Chebyshev.pi_ge_of_four_le`. Random-prime fingerprinting and standard sieving are established techniques; their use is credited, not claimed as a newly invented general hashing method. The contribution sought here remains the rigorously specified network-distance algorithm. Deterministic verification, the tripartition half and historical-priority review remain open.
