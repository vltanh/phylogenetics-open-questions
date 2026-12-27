# Source objective

[Tran and Wallinga](https://doi.org/10.4172/jhim.1000107) give the UPS objective in Algorithm 7 on page 12. They discuss alternative objectives on page 16. Algorithm 13 initializes the best score using a minimum and updates it using a maximum. The mathematical analysis takes larger UPS values to be preferable.

The interpretation of [Needleman–Wunsch](https://doi.org/10.1016/0022-2836(70)90057-4) calls erases existing gap symbols in each substring. The pseudocode leaves this convention unspecified. The singleton is reoptimized, so it may be split into two indels. When the full optimum is nonpositive the partition bound makes the positive-numerator branch unreachable. The ranking reversal itself uses strictly positive denominators.
