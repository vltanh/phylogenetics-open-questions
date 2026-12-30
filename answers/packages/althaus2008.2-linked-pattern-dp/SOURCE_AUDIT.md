# Source and scope

## Objective

[Ernst Althaus and Rouven Naujoks, *Reconstructing Phylogenetic Networks with One Recombination*](https://doi.org/10.1007/978-3-540-68552-4_21) appeared in Experimental Algorithms, WEA 2008, LNCS 5038, pp. 275–288. Section 2 specifies a unit change on ordinary edges and a switch fee between successive parental choices. Section 4.2 and Algorithm 1 optimize an ordered sequence of such choices by a two-state recurrence. For a fixed history, minimizing the ancestral states separately by site is valid. Suppression of unused degree-two vertices preserves unit-cost minima. The [paper](docs/paper.pdf) uses a nonnegative rational fee, including zero.

Section 4.3 constructs a network from a rooted recombinant and a backbone by splitting edges of the backbone. Algorithm 3 on p. 283 ranges over backbones with at least three leaves and a nonempty complementary recombinant. The package uses distinct backbone edges. If both parents use the same suppressed edge, the displays have the same ordinary tree cost and switching cannot lower it. The tree realization lemma covers that score with a constant history. Allowing zero recombinations gives the same optimum for inputs with at least four taxa. No condition forces a history to use both parents.

Section 6 on p. 287 asks for more speed on larger instances and permits a heuristic. The approximation controls the optimization objective on arbitrary ordered inputs. The polynomial algorithm returns one network with a history. The exact subset search returns one global optimum. Returning all tied labelled networks as contemplated in Section 2 can require factorial output. An application that keeps the original topology enumeration can use the blocked recurrence on any pair list without losing score ties.

## Algorithms and prior work

- [Fitch's recurrence](https://doi.org/10.1093/sysbio/20.4.406) gives the minimizing root masks and unit parsimony costs. The manuscript proves the incoming-state form and uses it for the tag substitution and nested-mask inequalities.
- [Prim's greedy method](https://doi.org/10.1002/j.1538-7305.1957.tb01515.x) computes a minimum spanning tree. [Kou, Markowsky and Berman](https://doi.org/10.1007/BF00288961) give the classical Steiner-tree approximation setting. To compare the Hamming spanning tree with a linked network optimum, the proof uses a single order of the taxa shared by both displays. This order works simultaneously for every site, independent of switch positions.
- Sections 4.4 and 4.5 of Althaus and Naujoks give pruning and an all-edge root-range computation. The latter is already linear in the backbone size times the alignment length. The time comparison targets the repeated calls of Algorithm 1 singled out in Section 4.5. [Lifshits, Mozes, Weimann and Ziv-Ukelson](https://logic.pdmi.ras.ru/~yura/papers/lifshits2007speeding.pdf) describe tabulation of short matrix products for Viterbi decoding. Here each attachment edge is packed separately so a pair address uses a block from each edge. Materializing a fresh string of all paired symbols before each lookup would defeat the speed bound.

## Interpretation of the tests

Section 5.1 of the source uses length 1000 with a nominal expected block length of 250. The [benchmark](checks/benchmark.py) uses this length and a deterministic alternation of quarters over symbolic backgrounds. The workload tests algorithmic scaling. It does not reproduce their simulation model, compare biological reconstruction accuracy or time their historical pruned executable. The stride sample is a deterministic thinning of a pair list, independent of the authors' pruning rules. The [verification guide](VERIFICATION.md) gives the build and replay commands.

The [proof map](docs/FORMALIZATION.md) specifies the distinction between the Lean optimization statements and the complexity analysis. The finite computational examples and the linked score bounds concern unit changes with one recombinant. Arbitrary directed cost matrices, multiple recombination events, automatic choice of the fee and biological inference accuracy are separate problems.
