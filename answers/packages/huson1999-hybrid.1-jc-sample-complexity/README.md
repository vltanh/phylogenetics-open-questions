# Sample-length lower bounds for clipped Jukes–Cantor neighbor joining

Partial answer to [`huson1999-hybrid.1`](../../../questions/huson1999-hybrid.1.json). The source asks how many sites neighbor joining needs under Jukes–Cantor evolution. [Original paper, §2.3.1, p. 6](https://doi.org/10.1145/347792.347812)

On a four-state Jukes–Cantor caterpillar with fixed branch lengths between one and three, two noncherries beat the two true cherries at the first join with high probability even for exponentially long samples when clipping at the sampling scale. The upper bound from Atteson's radius gives the matching worst-case exponential order for that variant. With clipping at the inverse count, the lower bound holds at each polynomial length and extends to a stretched-exponential fixed-confidence lower bound. The inverse-count exponent and other rules for handling saturation remain open.

- [Draft paper PDF](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Original formulation and prior work](docs/SOURCES.md)
- [Draft Lean statements](lean/NJCaterpillar/Main.lean)
- [Pinned standalone Palomar package](palomar-nj-caterpillar.tar.gz) and [metadata](lean/palomar/NJCaterpillar/formalization.yaml)
- [Exact small-instance checks](checks/verify.py), run with `python3 checks/verify.py`

The Lean draft has ten unfinished proofs. It encodes the iid four-state model, branch lengths, clipping, and probability of a strictly wrong first join. The finite conditional covariance proof, tensorization, and the sample-size upper bound are manuscript arguments. Lean and Comparator compilation were deferred.

The-Anh Vu-Le directed the work. OpenAI Codex (GPT-6.2) assisted with the manuscript, exact checks, and Lean statements.
