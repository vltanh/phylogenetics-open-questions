# A sublinear approximation for rooted recombination networks

[Wang, Zhang and Zhang (2001)](https://doi.org/10.1089/106652701300099119) ask for a performance guarantee when minimizing the number of recombinations in a perfect phylogenetic network. The [paper](docs/paper.pdf) gives a polynomial approximation on unordered binary characters with an observed all-zero ancestral row, irreversible ordinary gains and independent parental choice at each site.

For $H$ distinct rows, let $L$ be the size of a longest inclusion chain of their sets of derived characters. With $d$ the maximum number of distinct column supports in a nontrivial conflict component (zero if there is none), the returned cost $c$ satisfies

$$
 c\le \min\{H-L, 9\operatorname{OPT}^2,(d+1)\operatorname{OPT}\}.
$$

The algorithm returns a tree when the optimum is zero. For positive optimum the ratio is at most $\min\{3\sqrt{H-L},d+1\}$. A universal constant guarantee remains open.

The algorithm strips private sites from the set of distinct rows. When all remaining sites are shared, it removes the maximal profiles and then the maximal profiles of the remainder. Each such round consumes a different recombination in any realizing network. For $r$ rounds with total allowance $K$, the remaining markers give $2K+3r^2\le (18\operatorname{OPT}+3)r$. Reversing the schedule restores the missing rows by ordinary gains, donor unions and coordinatewise mixing. The algorithm compares this network with a global mutation path and paths attached along the conflict components. Projected profile counts, separated conflicts and the schedule provide a lower bound $B$ and a checkable ratio $c/B$ when $B>0$.

## Run the construction

From this directory with Python 3.10 or later, run

```sh
python3 -B checks/construct.py 00000 11111 11000 11001 10011 00010 10111
python3 -B checks/verify.py
```

The example has basic lower bound one. Its paid rounds give a lower bound of two, equal to the cost of the best construction. The [program](checks/construct.py) reports bounds, the selected construction and a network in topological order. Vertices store a state, earlier parent indices and a zero-based taxon index at each leaf. Each conflict in `packing` is a pair of support masks whose bit $i$ refers to input label $i$.

The [executable checks](checks/verify.py) compare the bounds with exact optima through four sites and validate the labelled graphs, directed state paths and cost. See the [replay summary](checks/results.json).

## Proof and sources

The [Lean proof map](docs/FORMALIZATION.md) links the numbered results to their proofs. [Verification](VERIFICATION.md) describes the pinned build, axiom audit, proof reference comparison and Comparator replay. The [source notes](docs/SOURCES.md) distinguish the unordered model from restrictions on crossover order.

The [Challenge](lean/palomar/WangNetworkSpine/Challenge.lean) contains the benchmark statements. The [Solution](lean/palomar/WangNetworkSpine/Solution.lean) applies the library proofs. The [Comparator configuration](lean/palomar/WangNetworkSpine/comparator.json) and [metadata](lean/palomar/WangNetworkSpine/formalization.yaml) accompany the [source archive](palomar-source.zip).

Lusheng Wang, Kaizhong Zhang and Louxin Zhang formulated the problem. The-Anh Vu-Le directed the research. OpenAI Codex assisted with the mathematics, manuscript, executable and formalization.
