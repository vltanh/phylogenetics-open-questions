# Reconstructing type-14 networks from quartet probabilities under the coalescent

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formalization and verification](docs/FORMALIZATION.md)

**Partial answer to [holtgrefe2026.4](https://arxiv.org/abs/2610.07855v1).** Figure 7 describes networks where reversing a path of top leaves preserves the induced quarnets. Here each reticulation has a single bottom leaf and the other generator sides have no extra leaves. The observations are distributions of unrooted gene tree topologies with one lineage per label.

## Quartet inversion

For the network multispecies coalescent (MSC) with at least three top leaves, quartet concordance factors identify the labeled network generically within this family. If the bottom set is known, recovery works at every interior inheritance vector and every finite positive internal length. The data determine the path order, the isolated parent label at each end, the inheritance probabilities and the effective path lengths. Either end can serve as the coordinate origin.

With only two top leaves and known physical bottom roles, a tie in any pair of inheritance probabilities suffices to distinguish the top reversal. The tie is observable. With a known top set, the order test in Theorem 13 certifies bottom roles on an open set with distinct inheritance probabilities, even under bounded measurement error. If all inheritance probabilities coincide, the quartet marginals of the unrooted quintet recover the parameters and bottom roles for the given top set.

The [exact calculator](msc.py) reads rational probabilities and spine survivals from [the example](examples/msc-six.json), computes all quartet probabilities by cutting the switched graphs, and reconstructs the parameters from the probabilities and labels. The inverse does not receive the true label roles.

```sh
python3 -B msc.py examples/msc-six.json
python3 -B checks/msc_oracle.py
```

The survival list runs from the outer left parent port through the top path to the outer right port. The function `recover(q, labels, bottom=None)` takes an exact quartet table keyed by unordered pairs of unordered label pairs. A supplied `bottom` fixes only the set of bottom labels. When the area test admits multiple assignments, the inverse reports ambiguity unless given the bottom set. The output chooses the lexicographically first top endpoint. It checks the full quartet law by substitution. For two top leaves use `short_probe(q, top, bottom)` to detect ties, `certified_order(q, top, bottom, error=0)` for ordered pairs forced by the observations and a uniform absolute error bound, or `recover_short(q, top, bottom)` for the homogeneous inverse.

## Displayed-tree comparison

The [displayed-tree calculator](type14.py) uses independent parent choices without the conditional MSC transition. A reversal can preserve every quintet probability in this model precisely when inheritance is complemented and the all-left and all-right switch masses agree. The balanced example permits both directions on quintets, while a sextet support event picks the direction. Metric quintets provide a separate distance test.

```sh
python3 -B type14.py examples/balanced-six.json
python3 -B checks/verify.py
```

The examples and checks use the Python standard library. See [the proof map](docs/FORMALIZATION.md) for the Lean commands and the boundaries of the analytic and network arguments. Arbitrary level-three competitors, additional side attachments and a full classification of five-label MSC networks remain outside the result.
