# Fast Neighbor Joining in absolutely fast-converging incremental reconstruction

This draft addresses [elias2009.2](../../../questions/elias2009.2.json).
It integrates Fast Neighbor Joining with short-quartet constrained insertion.
Each short-distance clique may have any size. Given the distance matrix,
reconstruction takes quadratic time and space. The deterministic guarantee
applies even when long distances are saturated. An explicit JC4 bound gives
recovery from polynomial-length sequences for every unrooted binary topology
with all edge lengths in a fixed positive bounded interval.

- [Manuscript PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Python implementation](checks/inc_fnj.py) and [reference checks](checks/check.py)
- [Draft Lean definitions](lean/IncFnj/Defs.lean) and [theorem targets](lean/IncFnj/Main.lean)
- [Standalone Palomar package](submission/palomar-submission.tar.gz) and [SHA-256](submission/SHA256SUMS)

Elias and Lagergren pose the question and prove the local radius in their
ICALP version, pp. 1264–1265 and Theorem 2. Zhang, Rao and Warnow's Theorem 8
combines short-distance clique constraints with quadratic insertion,
using cubic NJ and a square-root clique-size cap. The composition here keeps
their radius assumptions and replaces the local solver by FNJ. The proof
gives a linear test for legal insertion edges. [Elias and Lagergren](https://doi.org/10.1016/j.tcs.2008.12.040) · [Zhang, Rao and Warnow](https://doi.org/10.1186/s13015-019-0136-9)

Lagergren showed that improved disk covering with NJ has polynomial running time
and is fast converging. The original replacement suggestion speeds up its local
work. FastPhylo implements ordinary FNJ. Sparse Neighbor Joining has an optimal
global radius, fixed-tree consistency and large runtime benchmarks. [Lagergren](https://doi.org/10.1016/S0022-0000(02)00006-5) · [FastPhylo](https://doi.org/10.1186/1471-2105-14-334) · [Sparse Neighbor Joining](https://doi.org/10.1093/bioinformatics/btae701)

## Checks

Run `python3 checks/check.py` from this directory. The checks use the Python
standard library. They cover all labelled binary trees through seven leaves
under two clique policies, brute-force projection comparisons, distorted long
distances, a single-clique comparison with full NJ, and synthetic JC4.

For the optional native check, the upstream source commit is
`b814168ea5733ed8b9d487a62d757ef53bbde908` and its
[codeload archive](https://codeload.github.com/steven-le-thien/constraint_inc/tar.gz/b814168ea5733ed8b9d487a62d757ef53bbde908)
has SHA-256 `692c8ae2413897e975bccdc12db0d10614a4906deaa98bec226ea3f68c568a63`.
Extract it in scratch space and run `make constraint_inc CC='cc -fcommon'`
in the source directory. Install `DendroPy==4.6.4` in a Python environment
and place the source tree's `tools/check_binary.py` and
`tools/remove_internal_labels.py` on `PATH` with that environment's
interpreter. Run `python3 checks/native_check.py /path/to/constraint_inc /path/to/scratch`.
The flag restores the original common-symbol convention on newer GCC.
The test compares the upstream C assembler fed FNJ constraint trees to the
Python result on 12 finite additive matrices.

The repository and all-state PR history were checked for the stable question
ID and FNJ combinations with DCM, INC and sparse insertion. The adjacent BioNJ
package studies a different base method. The controlled comparisons here
establish implementation feasibility. Empirical accuracy under model
misspecification remains untested. [BioNJ PR #1741](https://github.com/vltanh/phylogenetics-open-questions/pull/1741)

## Lean and attribution

The standalone archive pins Lean 4 v4.37.0-rc1 and Mathlib commit
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, plus transitive dependencies.
Seven proofs are unfinished. The local FNJ radius and constrained-INC
correctness appear as explicit hypotheses. The draft targets the composition
and finite-sample inequalities. The tree projection algorithm, spanning-tree
bound and probabilistic model are in the manuscript. Lean elaboration and
Comparator are deferred.

Isaac Elias and Jens Lagergren posed the question and gave FNJ. Qiuyi Zhang,
Satish Rao and Tandy Warnow gave INC. The-Anh Vu-Le directed the catalogue work.
OpenAI Codex developed and drafted the composition, proof, tests and Lean targets.
