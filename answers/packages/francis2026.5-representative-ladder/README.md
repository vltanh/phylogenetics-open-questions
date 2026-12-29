# Optimal coverage of conflicting rooted triples by binary normal networks

For $n\ge 2$ taxa the maximum weight of rooted triples displayed by a binary normal network is the total weight minus the minimum mass of an unordered close pair. A network with $n-2$ reticulations attains it. For $n\ge3$ the sharp worst-case fraction is $1-1/\binom n2$. Under a cap $1\le r\le n-2$, balanced pendant groups guarantee at least $1-2/r$ of total weight.

The representative maximizes nonnegative displayed weight, allowing conflicts, extra displayed triples and near reticulations. The guarantee under a smaller cap is a lower bound. Reconstruction from a complete display set is a separate question. The [paper](docs/paper.pdf) gives the proof and the [source](docs/paper.tex) includes the finite counts for the competing templates.

Run `python3 -B src/representative.py checks/example.json` for an example, optionally adding `--cap 1`. The input declares `taxa` and a list of `triples`. A row `[a,b,c,w]` assigns weight `w` to `ab|c`. The label range is from zero to one less than `taxa`, and weights are nonnegative integers or rational strings. Negative node IDs in the output identify internal vertices. The reported weight is the certified displayed weight.

Without a binding cap the output lists the chosen terminal pair in `anchors` and gives the exact `omitted_weight` for $n\ge2$. A binding cap selects a template by its certificate density. A value of `null` for `optimal` leaves optimality undecided.

[Source and scope](docs/REPORT.md) · [Lean proof map](docs/FORMALIZATION.md) · [Verification](VERIFICATION.md)
