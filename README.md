# Exact LCS null tails and average radius-two ball size

Fu and Lou’s Theorem 3 gives the finite distribution needed for the significance test posed by Chvátal and Sankoff in 1975. The manuscript adds an exact computation parameterized by the deficit from a perfect match. Its radius-two recurrence has order 15 for every alphabet size. It also gives the leading term of the average size of the ball of strings reachable using at most two deletions and two insertions. [Paper PDF](docs/paper.pdf) · [TeX source](docs/paper.tex) · [Fu and Lou, §4](https://doi.org/10.1016/j.jspi.2007.03.063)

To obtain an exact upper-tail probability for two independent uniform four-letter words of length 100 with observed LCS length 98, run the first command. The other commands reproduce the finite checks and integer recurrence certificate.

    python checks/tail.py 100 4 98
    python checks/verify.py
    python checks/radius_two.py

The [uncompiled Lean draft](lean/LcsNullTail/Main.lean) has nine unfinished proofs. The [Palomar sources](lean/palomar/LcsNullTail/), [representation details](docs/REPORT.md), and [credits](docs/CREDITS.md) accompany the paper. The homogeneous uniform null, finite-length result, and upper-tail parameter are part of its scope. The binary limiting constant and variance order remain separate questions.
