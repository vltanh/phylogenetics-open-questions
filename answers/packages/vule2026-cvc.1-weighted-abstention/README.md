# Calibrating votes and abstentions in CVC

This answers part of the CVC authors' question about data-driven
weights. The draft gives calibrated edge weights under explicit
independence assumptions and sharp recovery conditions for a
controlled held-out block model.

- [Draft TeX](docs/paper.tex) and [PDF](docs/paper.pdf)
- [Exact finite checker](checks/verify.py)
- [Lean coverage](lean/README.md) and [standalone Palomar source](cvc-votes-palomar.zip)

Calibration of clusterings learned on the same graph and the full
published Leiden-CPM pipeline remain open.

With an unbalanced prior a pair of informative voters suffices when
one is known to be better than chance. At balance, the manuscript
exhibits distinct accuracies with identical vote laws. Run
`python3 checks/verify.py` for the exact rational examples and
the mask enumeration.
