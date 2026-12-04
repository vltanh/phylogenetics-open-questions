# Phylogenetic mixture spans for Young subgroups and the Johnson action

Colored partition flags span the fixed tensor space of a Young subgroup for every nonempty finite taxon set. This extends the equal-input construction to independently permuted blocks, including the four-state $3+1$ and $2+2$ actions.

For the Johnson action on two-subsets of a ground set of size $m\ge 6$, the three-taxon fixed space has dimension 16 and the mixture span has dimension 15. A single linear equation characterizes the span, and an explicit inverse reconstructs its elements from 15 orbital stars. The action is 2-closed, and a strictly positive invariant probability tensor lies outside the span.

Strictly positive parameters generate the same vector spaces in both families. The corresponding mass-one slices are signed affine hulls. The classification for arbitrary groups, convex-mixture membership and the Johnson analysis beyond three taxa remain open.

## Manuscript and checks

[Manuscript](docs/paper.pdf) · [LaTeX source](docs/paper.tex) · [Standalone archive](submission.zip) · [Palomar metadata](lean/palomar/YoungMixtures/formalization.yaml)

Run the exact Johnson certificate with `python3 checks/johnson.py`. To build the Lean project with its pinned dependencies, run `cd lean && lake build`.

The-Anh Vu-Le directed the work. OpenAI ChatGPT contributed the mathematical argument and original formalization. OpenAI Codex reviewed the mathematics and completed the Lean proofs. [Apache-2.0](LICENSE)
