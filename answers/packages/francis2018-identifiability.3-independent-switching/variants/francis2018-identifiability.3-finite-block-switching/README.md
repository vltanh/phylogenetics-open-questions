# Independent switching in tree-child networks

[Paper](docs/paper.pdf) · [Source](docs/paper.tex) · [Model and assumptions](docs/REPORT.md) · [Proof map](docs/FORMALIZATION.md) · [Verification](VERIFICATION.md)

**Claimed extension for `francis2018-identifiability.3`.** On the tree-child class of [Francis and Moulton](https://doi.org/10.1016/j.jtbi.2018.03.011), the probability of a specified letter at both members of each leaf pair identifies the network at a single site for known mutation fidelity outside a finite exceptional set. The conclusion allows arbitrary independent switching probabilities, including one half. With the network and mutation parameter fixed, two adjacent sites identify the probability at each named reticulation throughout the mutation range.

Write `z = 1 − kμ` for alphabet size `k` and per-alternative mutation probability `μ`. For a leaf pair, `k² Pr(e,e) − 1` is `k − 1` times the average of `z^D` over uniform resolutions, where `D` counts unsuppressed edges. The [ordered-history argument](lean/IndependentSwitching/Histories.lean) distinguishes cherries and orients reticulated cherries by evaluating the pair polynomials at one half and two. [Polynomial separation](lean/IndependentSwitching/Separation.lean) gives generic recovery. The [explicit bound](lean/IndependentSwitching/Radix.lean) applies whenever `2^R z < 1` for a reticulation bound `R`. For rational `z = a/b` in lowest terms it also suffices that `a+b > 2^R`. The [reconstruction program](checks/tree_child.py) reads path-length counts by modular arithmetic. This threshold is sharp for arbitrary length histograms on the probability grid. The collision examples make no assertion about realizability by networks.

| Data and regime | Conclusion |
| --- | --- |
| Known mutation probability and arbitrary switching | Single-site graph recovery outside a finite exceptional set, followed by [named rates](lean/IndependentSwitching/Landmarks.lean) from adjacent sites |
| Known mutation probability and a [small-switching budget](lean/IndependentSwitching/Main.lean) | Finite-block support recovery at every source mutation parameter, with a deterministic observation-error test |
| Matching distributions of conditional emission tables on at least two taxa | [Mutation calibration](lean/IndependentSwitching/Calibration.lean) and graph recovery. A published hidden Markov result supplies the tables from the process law for interior nonhalf rates |
| Exact transition matrix in arbitrary state order | [Interior rate multiset](lean/IndependentSwitching/HalfConjugacy.lean), including half rates. Nonhalf coordinates are determined up to a permutation and bit translations |

The exceptional set bounds where the single-site argument may fail. General graph recovery there with singular switching and joint recovery at unknown mutation probability with half rates remain open. The results concern exact population laws. The paper gives the graph interpretation and the cited external inputs. The numbered finite-law arguments are AI reviewed and Lean verified.

Run `python3 -B checks/verify_networks.py` for direct graph tests. The [verification guide](VERIFICATION.md) covers the [source archive](palomar-source.zip), exact examples and kernel replay.
