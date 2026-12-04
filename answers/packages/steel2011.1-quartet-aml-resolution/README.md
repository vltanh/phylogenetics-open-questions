# When ancestral maximum likelihood resolves the wrong quartet

The draft checks every deterministic ancestral assignment to the
nonconstant binary patterns on all three quartet topologies using
rational logarithm intervals. The surviving profiles give the exact
limiting probabilities of an incorrect resolved fit and a star.
The paper also proves that differential vanishing edge floors force
a wrong split with probability tending to one. The unrestricted
probability-one question remains open.

[Draft paper](docs/paper.pdf) · [Original question, p. 99](https://doi.org/10.1093/sysbio/syq069)

Run `python3 checks/certify.py` to reconstruct the site law, enumerate
49,152 assignments, and verify the strict score gap. The certificate
uses only the Python standard library. Exploratory floating-point
screening also examined 250,000 binary quartet parameter points,
finite-state quartets with three, four or eight states, and 80,000
five-tip binary trees. Candidate score gaps from local optimization
required restarts to check. Those trials yielded no certified
ordinary-AML example with limiting error probability one.

The standalone Palomar source archive includes TeX, PDF, the rational
certificate, and Lean 4.37.0-rc1 with Mathlib pinned to
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.
Seven theorem proof bodies remain unfinished. Lean and Comparator
execution were deferred. The Main, Challenge and Solution statement
files use the same seven draft declarations.
