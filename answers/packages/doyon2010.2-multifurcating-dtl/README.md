# Exact time-sliced DTL reconciliation of two multifurcating trees

For `doyon2010.2`, a fixed dated species tree may have simultaneous divergences of any degree. The algorithm finds an optimum DTL reconciliation of an arbitrary rooted gene tree with nonnegative uniform duplication, transfer, and loss costs. It processes a soft gene vertex of degree $k$ in $O(N3^k)$ operations, where $N$ counts subdivided species segments. A hard gene vertex of degree $k>2$ requires a single simultaneous speciation and uses a bipartite assignment in $O(Nk^2)$ operations. The binary restriction is Doyon et al.'s Algorithm 1. [Original question and model, §4 p. 104 and §2](https://doi.org/10.1007/978-3-642-16181-0_9)

The new step is to allocate disjoint gene-child groups to the daughters of a species divergence. [Jacox et al., Theorem 2.2 and Proposition 2.4](https://doi.org/10.1093/bioinformatics/btw778) give the earlier soft-resolution algorithm for a dated binary species tree. [Stolzer et al., §§2–3](https://doi.org/10.1093/bioinformatics/bts386) allow a nonbinary species tree and optimize a different event model on a binary gene tree. The [catalogue's hard-polytomy profiles](https://github.com/vltanh/phylogenetics-open-questions/pull/40) count transfer-free maps.

## Run

Use Python 3.10 or newer, with the standard library.

```sh
python3 checks/reconcile.py checks/example.json
python3 checks/verify.py
```

The species JSON lists vertices in postorder. A leaf has a unique `taxon` and date zero. A divergence has a positive integer `date` and the indices of two or more younger children. A gene leaf is a species taxon, and a gene divergence is an array of at least two subtrees. The default resolves gene polytomies. Set `"hard_polytomies": true` to require each higher-degree gene vertex to be a single simultaneous species-boundary event. Event costs are nonnegative integers. The output is an optimal event history, or JSON `null` if the hard constraints cannot be reconciled. Each event's `segment` gives its lower original species vertex and the younger boundary rank of its open slice. Each event's `cost` is the total cost of its descendant history. The example has a three-daughter speciation with zero cost.

The verifier compares 21,872 soft cases against 228,288 explicitly scored local refinements and 21,872 hard cases against a fixed-topology scorer. It tests empty receiving sets, infeasible hard polytomies, repeated gene taxa, shared species dates, all-zero costs, and same-slice TL closure by exhaustive arc relaxation. It checks the returned histories against the input topology and event rules and compares the matcher against all injections on 20,412 sparse cost matrices. These checks and the TeX build ran. Lean and Comparator compilation were deferred.

## Files and proof status

- [Draft paper](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Lean definitions](lean/MultifurcatingDTL/Defs.lean) and [draft statements](lean/MultifurcatingDTL/Main.lean)
- [Challenge](lean/palomar/MultifurcatingDTL/Challenge.lean), [Solution](lean/palomar/MultifurcatingDTL/Solution.lean), [Comparator](lean/palomar/MultifurcatingDTL/comparator.json), and [Palomar metadata](lean/palomar/MultifurcatingDTL/formalization.yaml)
- [Standalone source archive](submission/palomar-submission.tar.gz) and [SHA-256](submission/SHA256SUMS)

The seven proof bodies in Main and the matching Challenge are unfinished. They state the subset assignment identity, TL shortening, exact mixed-mode table existence and correctness, optimum attainment at the stem, binary boundary specialization, hard matching identity, and subset transition count. The concrete calendar construction and runtime analysis are in the paper and implementation. Lean is pinned to `v4.37.0-rc1` and Mathlib to `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

Doyon, Scornavacca, Gorbunov, Szöllősi, Ranwez, and Berry posed the question and published the binary algorithm. The-Anh Vu-Le directed the contribution. OpenAI Codex assisted with the mathematics, manuscript, Python, and Lean draft.
