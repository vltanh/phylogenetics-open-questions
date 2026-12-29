# Fixing hybrid lengths at zero during level-one quartet search

A Julia search uses SNaQ topology moves and fixes both physical lengths entering each hybrid at zero throughout fitting. For simple binary level-one networks, a linear-time screen finds exactly the edges admitting equal parental and hybrid ages with strictly positive ordinary durations. A first-coalescence recursion gives a logarithmic error bound for exhaustive quartet pseudo-deviance minimization on a finite grid.

The constraint is optional and requires biological justification. Parental choices are independent for the sampled lineages. The error bound applies to exact scores on a supplied finite topology list. Stochastic topology search and floating-point optimization have no global guarantee. A synthetic example with positive generating lengths gives a faster restricted fit with a worse score.

[Paper](../../../answers/packages/snaq.3-horizontal-hybrid-search/docs/paper.pdf) · [Proof map](../../../answers/packages/snaq.3-horizontal-hybrid-search/docs/FORMALIZATION.md) · [Julia search](../../../answers/packages/snaq.3-horizontal-hybrid-search/horizontal.jl) · [Reproduction](../../../answers/packages/snaq.3-horizontal-hybrid-search/VERIFICATION.md)
