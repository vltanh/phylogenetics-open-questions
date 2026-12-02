# A certified approximation for binary-character recombination networks

[wang2001.1](../../../questions/wang2001.1.json) asks for an approximation guarantee for a minimum-recombination perfect phylogenetic network. This [draft](docs/paper.pdf) constructs a network in polynomial time for the original unordered binary-character setting with an observed all-zero row fixed as the ancestral state. Recombination chooses the parental state separately at each coordinate. The guarantee counts recombination nodes. An input-independent constant for unbounded conflict components remains open.

Let $H$ be the number of distinct rows and $L$ the longest inclusion-chain size among their sets of derived characters. Define $H_i,L_i$ on each nontrivial component of the conflict graph. The algorithm constructs a network with exactly
$$
A=\min\bigl(H-L,\ \sum_i(H_i-L_i)\bigr)
$$
recombinations. It supplies a certified lower bound $B$ from the published conflict-component and haplotype bounds. The returned approximation ratio is $A/B$ when the optimal cost is positive. If each component has at most $d$ distinct column supports, the ratio is at most $2^d-2$. This gives a constant factor on every fixed-width class. The algorithm is exact when there is a saturated global chain or when every nontrivial component uses one recombination in its chain construction.

A longest chain gives the best count for a single mutation path with terminal recombination and copy nodes. For the decomposed construction, observed profile fibres and their support unions form a laminar family that supports grafting the local networks. This adapts the published incompatible-character decomposition to the specific constructive approximation. Global optimality of the separate subproblems is unnecessary. The manuscript credits the earlier structural result and distinguishes its counterexamples to unrestricted additive optimality. [Wang, Zhang and Zhang, 2001](https://doi.org/10.1089/106652701300099119) [Gusfield, Hickerson and Eddhu, 2007, Theorem 3.2](https://doi.org/10.1016/j.dam.2005.05.044) [Myers and Griffiths, 2003, Eq. (4)](https://doi.org/10.1093/genetics/163.1.375) [Gusfield et al., 2007, Theorem 1 and §5.3](https://doi.org/10.1089/cmb.2006.0137)

## Exact replay

From this directory with Python 3.10 or later:

```sh
python3 checks/construct.py 0000 1000 0100 1100 0010 0001 0011
PYTHONDONTWRITEBYTECODE=1 python3 checks/verify.py
sha256sum -c palomar-source.zip.sha256
```

The example has optimum two. The command outputs the upper and lower counts and an explicit DAG in topological order, with zero-based original row labels at the leaves. Validation checks that each normal edge has no losses, each active character has just one gain, each reticulation receives a parental bit at every coordinate, and each state class has the required directed paths. Replay also checks the longest-chain search against a brute-force oracle and the exact constructions for full cubes and 64 independent-component fixtures. Full counts are in [results.json](checks/results.json).

## Lean and Palomar

The [definitions](lean/WangNetworkSpine/Defs.lean) specify an all-zero rooted matrix, the conflict components, inclusion chains, labelled network validity, and the exact counts. The [theorems](lean/WangNetworkSpine/Main.lean) state the construction, certificate and exactness classes for the compressed matrix, along with their lower-bound obligations. The proof of preprocessing with duplicate columns, coordinatewise inheritance under grafting, and the reference algorithm's operation counts are in the manuscript. The draft has thirteen unfinished proofs. Lean and Comparator compilation were deferred. The standalone [Palomar source archive](palomar-source.zip) pins Lean 4.37.0-rc1 and Mathlib and contains the matching Challenge and Solution source.

Lusheng Wang, Kaizhong Zhang and Louxin Zhang formulated the question. The-Anh Vu-Le directed the research. OpenAI Codex developed the constructive certificate, proof and reference implementation and drafted the Lean.
