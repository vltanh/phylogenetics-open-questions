# When a BAli-Phy alignment can be accurate before the chain mixes

Every optimum of the BAli-Phy 3.5.0 weighted column score disagrees with the reference on at most twice the mean number of discrepant residues in the retained samples. The factor is sharp even if the reference path is unavailable. In a reversible block model, exact decoding by every optimum is equivalent to a strict match majority in every block. Conditional on the scalar history $z$, success has probability $q(z)^b$ for $b$ blocks with single-block majority probability $q(z)$. A trace of length 120 gives a per-variable ESS display of 4 and conditional success above 0.99999 for 900 blocks.

This mechanism separates scalar mixing, alignment mixing and accuracy of a decoded alignment. The reported summaries alone do not identify the cause of the accuracy observed by Gupta, Zaharias and Warnow. Testing that attribution requires the retained traces.

[Paper](../../../answers/packages/gupta2021.1-decoding-without-mixing/docs/paper.pdf) · [Proof map](../../../answers/packages/gupta2021.1-decoding-without-mixing/docs/REPORT.md)
