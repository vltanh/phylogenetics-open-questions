# Exact normalized NNI scoring for maximum-likelihood supertrees

The solver optimizes the exponential Robinson–Foulds likelihood of
a binary supertree with fixed input error parameters and partially
overlapping taxon sets. It evaluates each nearest-neighbor interchange
using the normalizer of the restricted candidate topology. Exact
strict ascent stops at a local maximum in the NNI neighborhood.
[Question steel2008.5](../../../questions/steel2008.5.json)

- [Paper](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Search and normalizer code](code/rf_search.py) and [verification](VERIFICATION.md)
- [Source audit](SOURCE_AUDIT.md) and [Lean scope](lean/palomar/RFSearch/formalization.yaml)
- [Standalone source archive](submission.zip) and [SHA-256](SHA256SUMS)

Run the exact checks from the package directory with Python 3.10 or later.

    python -B checks/verify.py
    python -B checks/independent.py

Trees are undirected adjacency maps with nonnegative leaf IDs and
negative degree-three internal IDs. From the `code/` directory,
import `climb` from `rf_search`. Pass an initial binary tree and
pairs of observed trees with exact rational weights
`q = exp(-2 beta)`. Each observation uses a subset of the candidate
leaf set. A common outgroup converts rooted RF to this representation.
The implementation evaluates the exact likelihood at the supplied
rational weights. A rounded weight defines an approximation to the
intended real-valued model.

Mike Steel and Allen Rodrigo posed the search question. David Bryant
and Mike Steel developed the corrected RF normalizer. The-Anh Vu-Le
directed the work. OpenAI Codex contributed the mathematics, code,
checks and formalization.
