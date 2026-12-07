# Bounded-deficit LCS upper tails and radius-two mean ball size

The [manuscript](docs/paper.pdf) counts pairs of independent uniform words whose longest common subsequence falls within a fixed deficit of a perfect match. For deficit two it gives a recurrence for every positive alphabet size and the leading coefficient of the mean radius-two fixed-length Levenshtein ball for a fixed alphabet.

The commands compute the exact upper tail for independent four-letter words of length 100 at score 98 and replay the arithmetic checks.

```sh
python checks/tail.py 100 4 98
python checks/verify.py
python checks/radius_two.py
```

The [audit](docs/REPORT.md) describes the scope of the recurrence and the independent finite CDF formalization. The [TeX source](docs/paper.tex) and [credits](docs/CREDITS.md) accompany the manuscript.
