# Shared all-root conflict resolution for displayed-tree deep coalescence

**Status: Claimed**, for the binary tree-child setting of **wawerka2021.6**.
The duplicate catalogue entry **wawerka2022.6** refers to the same extension;
it is not a separate result or submission.

The question asks to extend Wawerka et al.'s dynamic program to unrooted gene
trees. This package computes one row for each directed gene-edge component,
obtains all relaxed rooting scores in `O(|G||N|)` time, and retains the
source's conflict-driven exact search. It also handles several gene trees
against **one common displayed species tree**, nonnegative weights, repeated
gene labels, missing species, and separately constrained rooting edges.

For `r` reticulations, the exact search uses at most `2^(r+1)-1` calls and
`O(2^r |N| sum_i |G_i|)` arithmetic operations with the data structures
specified in the paper. Its output is one optimal displayed tree and one
allowed rooting for each gene. The independent exhaustive checker validates
the Python prototype against direct LCA scoring of every displayed tree and
allowed root on 240 small instances.

## What is new and what is credited

The contribution is the shared all-root evaluation of the literal source
recurrence, its exact root-subdivision correction, and the common-switching
conflict certificate for weighted multiple genes. Root scores combine the
two opposite rows **before** minimizing their common species placement.
Only one globally selected rooted witness per gene is traced.

The rooted relaxation, its lower bound, and its regular-scenario certificate
come from [Wawerka et al. (2022)](https://doi.org/10.1186/s13015-022-00218-8),
Proposition 9 and Theorems 12 and 17. Fixed-species-tree linear-time unrooted
DC scoring already exists [Górecki–Eulenstein (2012)](https://doi.org/10.1007/978-3-642-32241-9_45).
We claim neither a new exhaustive-switching worst-case bound nor an
extension to arbitrary networks. See [RESEARCH_LOG.md](RESEARCH_LOG.md).

## Paper and formal draft

- [Draft paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Exact theorem map](THEOREM_MAP.md), including all semantic prerequisites.
- [Lean project](lean/AllRoot/Main.lean), pinned to the reference layout's
  Lean/Mathlib versions.
- [Verification record](VERIFICATION.md).
- [Palomar submission instructions](PALOMAR.md).

The Lean solution has complete proof terms and **no admissions or custom
axioms in the source**. It has been reviewed for correspondence with the
paper, but **has not been compiled or kernel-checked**. The intentionally
incomplete Challenge file contains the evaluation holes. No Comparator,
NanoDa, Palomar submission, acceptance, or human line-by-line review is
claimed.

The new rerooting identity is proved on actual finite rooted components,
and instantiated with the literal finite-network row algebra. The common
completion and weighted optimum are proved with the published rooted
lower-bound and certificate facts explicit as premises. Those old
graph/LCA semantic facts are cited, not re-formalized. The paper and theorem
map describe this same boundary.

## Run

Python 3.10 or newer, standard library only:

```sh
python solver/allroot.py < solver/example.json
python checks/verify.py
python checks/package.py --check
```

The example contains two individually regular witnesses whose demands
conflict across genes. Its exact optimum is `-17/6`, and the solver uses
three search nodes. Negative values are valid: the source DC convention is
the sum of `(species-path length - 1)` over gene arcs, including repeated
gene labels. The root-subdivision constant is `|E(G)| + 1`.

Input JSON has a `network` object with directed `edges` and integer-keyed
leaf `labels`; `genes` has undirected edges, leaf labels, and optional
`allowed_roots`. `weights` may contain integers or rational strings such
as `"2/3"`. Species labels are distinct; gene labels may repeat. Every gene
label must occur in the network. The root has two children, nonroot tree
nodes have indegree one/outdegree two, and reticulations have indegree
two/outdegree one. Every internal network node has a nonreticulation child.

The prototype implements the linear shared-message schedule directly.
Its contraction scans and diagnostic LCA routine favor clarity over the
paper's optimal auxiliary data structures, and parent tables are retained
during recursion. The paper qualifies these differences explicitly.

## Rebuild the submission files

```sh
python checks/package.py
```

This synchronizes independent Challenge/Solution modules, audits statements
and admissions, and creates `submission/palomar-source.zip` plus a SHA-256
manifest. The script never invokes Lean. The PDF is included as already
built; the documented LaTeX command is in `VERIFICATION.md`.

Original question: [WABI 2021, conclusion](https://doi.org/10.4230/LIPIcs.WABI.2021.17).
Layout reference: `fischer2025-perfect.3-fixing-taxon-extremum`.
