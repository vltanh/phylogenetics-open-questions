# Traversing fixed reticulation tiers of ranked tree-child networks

This draft advances `nakhleh2005-networks.2`. It proves fixed-reticulation connectivity under Moulton and Spillner's rNNI* moves, which change one family in the ranked cluster chain. The same proof gives a target-directed local step computable in polynomial time. Reverse search enumerates a tier exactly once with polynomial delay and polynomial working space. Every move stays in the tier, and there are at most four moves between successive outputs.

For a feasible event-type profile, the intermediate family between a tree event and an immediately following reticulation event is invariant when the profile is held fixed. The tree–reticulation–tree profile on four labels has exactly six components of size three.

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Lean theorem map](docs/theorem-map.tsv) · [Standalone Palomar source](submission/palomar-source.zip)

## Source and scope

Nakhleh and Wang ask for efficient network-space traversal in §7, p. 98. Their §3.2 describes time equality at reticulation arcs and strict time increase along tree arcs. The draft studies the binary temporal tree-child subclass under the modern convention that an indegree-one child can be a labelled leaf. A ranking of the strict event quotient makes those networks into states of the ranked model. [Original question](https://doi.org/10.1007/11567752_6)

Moulton and Spillner's Theorems 3.2 and 4.2 supply the chain encoding and connectivity in the full ranked model. Their proof can pass through networks with different reticulation counts. The fixed-tier graph, its parent rule and the fixed-profile obstruction are the draft results. Related published work gives rSPR and rNNI paths in the more general rooted binary class and SNPR paths in the tree-child class without requiring synchronization of intermediate networks. [Ranked networks](https://doi.org/10.1007/s00285-025-02265-2) · [General rooted rearrangements](https://doi.org/10.1371/journal.pcbi.1005611) · [Tree-child SNPR](https://doi.org/10.1016/j.jtbi.2017.03.032)

An all-state PR search found no PR for this exact question ID. PR #674 treats Hamming bounds, metric distortion and shortest paths in the ambient rNNI* graph. Our algorithm traverses a fixed tier and its total route length need not be optimal. The scope is ranked states, so forgetting ranks can repeat an unranked topology. The proof does not bound the total length of the target route by a polynomial. [Related PR #674](https://github.com/vltanh/phylogenetics-open-questions/pull/674)

## Reproducing the checks

Run the Python 3 reference implementation and finite checks from this directory.

    python checks/verify.py
    python checks/package.py

`checks/traverse.py` implements deterministic routing and stackless reverse search. The checks independently enumerate 328,435 maximal chains in 15 tiers on two through six labels; test 127 routes, full reverse walks through four labels, and exact move spacing between outputs; and confirm the six profile-preserving components on four labels.

The Lean toolchain is pinned to `leanprover/lean4:v4.37.0-rc1` and Mathlib to `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The Palomar v0.4 metadata follows schema revision `99c678e569c7c4c0772db297c5ddd5e4c9b6322e` with schema SHA-256 `25ff6b25ca4511635aff4443cf20480c15e59dddf19591c730950b442ea54fce`.

The six Lean proof bodies are unfinished, and Lean and Comparator execution were deferred. The Lean statements model cluster chains, the first-step graph, tier reachability, existence of a convergent routing function and the profile invariant. The ranking bridge, algorithmic resource bounds, and reverse search are in the paper and reference code.

Luay Nakhleh and Li-San Wang posed the original question. Vincent Moulton and Andreas Spillner introduced the ranked moves and the chain representation. The-Anh Vu-Le directed the work, and OpenAI Codex developed the proofs, exact checks, and draft Lean statements.
