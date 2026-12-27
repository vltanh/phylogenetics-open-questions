# An exact false bridge from a specified NANUQ–Neighbor-Net pipeline

The [manuscript](docs/paper.pdf) gives a six-taxon level-3 network under the
network multispecies coalescent with independent inheritance. All fifteen
quartets are nonanomalous and the exact population NANUQ distance is
noncircular. The 2007 Neighbor-Net recurrence with the specified canonical
lexicographic convention gives a unique nonnegative least-squares fit with
the false internal bridge `ce | abdf` of weight `1/4`. The true internal
bridge `ab | cdef` remains. Two of four admissible circular orders produce the
false bridge. The broader question in [TINNiK (2024)](https://doi.org/10.1186/s13015-024-00266-2)
remains Partial.

The [witness](examples/witness.json) gives the graph, exact parameters,
quartet laws and distance matrix. Pass the matrix `D` to `lex_order` or
`all_orders` in the [reference implementation](algorithm/neighbor_net.py).
The manuscript gives the active weights and the exact least-squares identity.

Run `lake build` in `lean/`. The 34 [verified targets](lean/palomar/FalseBridge/comparator.json)
cover the literal graph, quartet laws from the finite coalescent kernel,
deterministic ordering, real projection and finite stability bounds. The
manuscript gives the continuous-time interpretation, the bridge argument
using NANUQ Proposition 30, and the open-neighborhood and sampling proofs.

The [standalone archive](submission.zip) contains the manuscript, witness,
reference implementation and Lean package. Verify it with
`sha256sum -c submission.sha256`.

The-Anh Vu-Le directed the work. OpenAI ChatGPT collaborating agents
developed the construction, manuscript and proofs. [Apache-2.0](LICENSE).
