# Exact near-between languages for two sequence graphs

**Catalogue question** `hein1990.2` concerns near-optimum comparison of two finite sequence graphs. The input model here is a pair of finite DAGs spelling words over a finite alphabet, with unit insertion, deletion and substitution costs.

**Literature resolution of the original proposal.** Hein's 1990 discussion asks to apply near-optimum graph-comparison methods to investigate strings almost between two sequence sets. Schwikowski and Vingron's weighted detour graphs implement this proposal using regular fork alignments. Section 6 specifies the support condition on center letters. Its weighted graph can retain additional paths above the detour limit; the weights remain part of the method. This implements the historical investigation proposal, without claiming the exact unrestricted language proved below. [Hein (1990)](https://doi.org/10.1016/0076-6879(90)83041-7), [Schwikowski and Vingron (2003)](https://doi.org/10.1016/S0166-218X(02)00288-3).

**Claimed.** For the unrestricted unit-edit model, the full language is the budgeted insertion closure of regular fork centers. Every letter paired with two blanks costs two. Regular forks suffice up to excess one, with a sharp failure at excess two. The output DAG has at most `(B+1)|V₁||V₂|` states for absolute budget B and input DAGs after epsilon normalization. For two copies of the binary word consisting of n zeroes and excess 2k, every epsilon-NFA needs at least `(n+1)(k+1)` states and a rectangular automaton attains the bound.

[Paper (PDF)](docs/paper.pdf) · [LaTeX source](docs/paper.tex) · [Attribution and literature search](docs/CREDITS.md)

## Implementation

`checks/detours.py` builds the graph from topologically numbered input DAGs. It accepts empty words, epsilon edges and multiple finals. Calling `python3 checks/verify.py` compares all output words in 256 small instances against an independent edit-distance dynamic program, then checks the first regularity counterexample.

## Lean and Palomar

The package pins Lean and Mathlib v4.36.0. Run `lake build` in `lean/`. The [challenge](lean/palomar/EditDetour/Challenge.lean), [solution](lean/palomar/EditDetour/Solution.lean) and [metadata](lean/palomar/EditDetour/formalization.yaml) map four paper theorems to nine declarations. The challenge stubs are intentional. The original pinned build and all nine unchanged targets passed on December 1, 2026. Comparator accepted them with con-ron, NanoDa and Lean kernels. The enforcing full audit checked 198 library/Solution declarations and permits only `propext`, `Classical.choice`, and `Quot.sound`. All original Lean files and configuration remain unchanged. Static source and official v0.4 metadata schema checks passed.

| Paper | Lean declarations |
| --- | --- |
| Theorem 1, optimal alignments and regular-fork insertion closure | `pair_optimum`, `fork_optimum`, `unrestricted` |
| Theorem 2, sharp excess threshold | `one_slack`, `two_slack` |
| Theorem 3, product graph language and decreasing rank | `graph_language`, `acyclic` |
| Theorem 4, exact binary state requirement | `state_lower`, `state_upper` |

The graph equivalence fixes arbitrary initial and terminal input vertices. Taking their union handles sets of terminals. The paper counts the reachable budget layers of the graph and describes epsilon normalization and candidate-edge enumeration. The executable checks normalization. These counting and implementation steps are explained in the paper alongside the Lean path and rank statements.

The [source and verification report](docs/VERIFICATION.md) distinguishes the published regular-fork method from the claimed exact unit-edit extension. [Submission instructions](SUBMISSION.md), [standalone archive](submission.zip), and [checksum](submission.zip.sha256) support reproduction. No external registry acceptance or human peer review is claimed.
