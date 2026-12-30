# Validating Neighbor-Net splits after order selection

A common pairwise error bound gives simultaneous inference for Neighbor-Net after order and feature selection. It controls order compatibility, labelled isolation scores, tree tests and population nonnegative least-squares weights, including in a misspecified order. A dual certificate covers an approximate fit. An exact additive tree can produce crossing positive weights in a wrong-order projection while both labelled scores vanish. With fixed taxa, shrinking bounds and vanishing failure probability, the order tests and support decisions are jointly consistent, subject to the stated optimization tolerance.

A common circular order permits interpreting the labelled scores of a tree-distance mixture as average split lengths. Without this assumption, a positive projection weight need not be a signal in the input trees. Calibration for independent bounded replicates allows dependence among pairs. The accelerated quartet test has additional order and signal conditions. Error control is simultaneous over choices and does not condition on the selected order.

[Paper](../../../answers/packages/neighbor-net.2-circular-validation/docs/paper.pdf) · [Proof map](../../../answers/packages/neighbor-net.2-circular-validation/docs/FORMALIZATION.md)
