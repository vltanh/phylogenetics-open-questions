# Parallel rooted SPR for weighted gene-duplication parsimony

This draft addresses `duptree.3`. It implements the complete rooted SPR neighborhood of a supplied species tree under DupTree's fixed-root weighted duplication objective. Independent workers score the possible reattachments of each pruned subtree. A deterministic reduction supports strict best improvement and a bounded queue across equal-score trees.

The [manuscript](docs/paper.pdf) derives the range-update scoring, work bound and queue certificate. The [source audit](SOURCE_AUDIT.md) compares the original paper, released executable, and related algorithms. Gene rerooting, topological constraints and matching the native randomized trajectory are outside the implementation. Genome-scale runtime remains unmeasured.

## Use with a C++17 compiler

```sh
c++ -std=c++17 -O2 -pthread checks/duptree_parallel.cpp -o duptree_parallel
c++ -std=c++17 -O2 -pthread checks/verify.cpp -o verify
./verify
./duptree_parallel 4 species.newick genes.newick 500
```

Supply one binary rooted Newick species tree, then one binary rooted gene tree per nonblank line in a separate file. Use unquoted species labels and label every gene tip with its species. A gene can omit species or repeat the same species label. An optional nonnegative integer followed by a tab sets a gene's weight before its Newick tree. Scale rational weights to a common denominator to preserve the exact ordering. Internal support labels and branch lengths are ignored.

The optional fourth argument caps the number of distinct topologies admitted to the queue at a given score. Omitting it runs strict best-improvement search. The queue reports whether the final plateau was truncated. The example can be reproduced with `((a,b),(c,d));` as the species tree and two lines of `((a,c),(b,d));` as the gene file.

## Lean and Palomar

Lean 4.37.0-rc1 and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` are pinned. All six Lean proofs are explicit placeholders. Lean and Comparator compilation were deferred. The Lean targets use laminar clades, a range-update array and finite reductions over candidates. The actual thread executor, the full queue evolution and timing analysis are described in the manuscript and C++ implementation.

The [standalone Palomar source archive](submission/palomar-submission.tar.gz) includes pinned Lean sources, TeX/PDF, and the independent C++ implementation and checks. Verify against [SHA256SUMS](submission/SHA256SUMS). Regenerate it with `python checks/sync_palomar.py` followed by `python checks/package_submission.py`.

André Wehe, Mukul S. Bansal, J. Gordon Burleigh and Oliver Eulenstein presented DupTree and posed the question. The-Anh Vu-Le directed the catalogue work. OpenAI Codex developed the derivation, implementation, checks, manuscript and draft Lean. This is an unreviewed draft.
