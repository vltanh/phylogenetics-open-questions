# Exact checks

Run the commands in [Verification](../VERIFICATION.md) from the package root. Python uses rational arithmetic. For JSON inputs use integers or fraction strings.

## Tree-child reconstruction

[Graph tests](verify_networks.py) enumerate legal ordinary and reticulated cherry expansions on labelled leaves through four taxa. Canonical vertex addresses use a tree path to a labelled leaf and its length. For each generated graph, the test deletes one entering arc per reticulation in every parent assignment. It measures each leaf distance by tracing the selected parents to the common ancestors. The [decoder](tree_child.py) receives the pair averages, known rational fidelity and a reticulation bound, recovers length frequencies by modular arithmetic, reconstructs the ordered reductions and reverses them. The canonical addresses check the recovered graph independently of its internal labels.

For the adjacent-site data, the test enumerates initial assignments and independent switch masks. The decoder fits named probabilities by recomputing residual moments with previously identified probabilities and later probabilities fixed at zero. It checks all supplied pair moments. Cases include frozen, deterministic, fair and intermediate switching and a nested example on five leaves. Direct summation over internal vertex letters checks binary mutation emissions on representative graphs.

## Finite blocks

[The block checks](verify.py) compute the binary mutation distribution of a network with arcs from the root to tree parents `u,v`, leaves `a,b` below those parents, a shared child `h` and a leaf `c` below `h`. They sum over internal letters in each unsuppressed resolution and compare block scores to an ordinary tree. The [JSON fixture](example.json) uses a uniform root, mutation probability `1/10` and switching probability `1/100000000`.

The [support program](recover.py) expects a library and a reticulation bound. A supplied block table maps comma-separated symbol indices to masses. The `switch_budget` field bounds the chance of leaving the initial label over the whole block. One may use one minus the independent no-switch product or the sum bound. The optional `l1_error` must cover the sum of absolute errors over the block table. The program checks elementary mass consistency. A user-supplied bound still requires independent justification.

## Unlabelled transition matrix

[Matrix tests](verify_rates.py) permute state indices, include repeated and half rates, verify quotient entries and test an endpoint conjugacy. The [rate program](rates.py) accepts a strictly positive symmetric stochastic matrix and a base index. It groups equal rows, identifies coordinate neighbours in the squared quotient, appends the fair bits and checks every reconstructed entry. Its [fixture](rate_example.json) is a permuted transition table.
