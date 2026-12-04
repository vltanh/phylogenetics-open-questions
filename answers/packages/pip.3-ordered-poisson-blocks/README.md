# Poisson indel inference with interval deletions and inserted blocks

Independent Poisson interval events remove contiguous live runs. A long insertion creates a block whose letters have secondary coordinates, allowing later point insertion and deletions within the block. Given the marked events, a pruning calculation and an ordered cell-and-atom recursion integrate all ordinary point histories and extinct columns. Reversible event refresh and alignment split-and-merge moves give collapsed posterior inference on a fixed tree. [Draft PDF](docs/paper.pdf) · [TeX source](docs/paper.tex)

The deletion intensities and locations are exogenous. A mark removes every live character in its spatial footprint, so the number removed is random. The model covers atomic long insertions and deletions. Sequence-dependent run lengths and slippage that copies live sequence remain outside its factorization.

## Run the checks or sample a synthetic alignment

From this directory, run `python checks/verify.py`. The implementation uses only the Python standard library, including floating-point logarithms for likelihoods.

```python
from poisson_blocks import Model, Tree, sample, singleton_alignment

# Tree leaves are nodes 1 and 2, in that row order.
tree = Tree(parent=(-1, 0, 0), duration=(0.0, 1.0, 1.2))
model = Model(tree, alphabet_size=2, point_rate=1.1, death_rate=0.8,
              decay_rate=0.6, shock_rate=0.3, block_rate=0.2,
              track_point_rate=0.4, track_shock_rate=0.3)
initial = singleton_alignment(((0, 1), (0, 0, 1)))
for alignment, events in sample(model, initial, iterations=100,
                                update_alignment=True, seed=4):
    pass
```

The row states are integers from zero through the alphabet size minus one, and the gap is `-1`. Use `update_alignment=False` for a supplied fixed alignment. The sampler holds the tree, substitution and event rates fixed. [Implementation](poisson_blocks.py) · [Checks](checks/verify.py)

The Lean draft has six unfinished proofs. It states the ordered recurrence, interval contiguity, integrated edge weight and acceptance-balance identities. The conditional Poisson construction, pruning and irreducibility are proved in the manuscript. Lean and Comparator execution were deferred. [Standalone Palomar source](submission/palomar-submission.tar.gz) · [SHA-256](submission/SHA256SUMS)

Alexandre Bouchard-Côté and Michael I. Jordan formulated the question. The-Anh Vu-Le directed the research. OpenAI Codex assisted with the proofs, implementation, checks and Lean draft.
