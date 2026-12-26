# Faster likelihood and expectation calculations for zeta-SMUVE

Catalogue question [cartwright2009.6](../../../questions/cartwright2009.6.json) asks how to reduce SMUVE's cubic time and quadratic memory. The draft gives a causal convolution method, a streaming approximation, and a first-exit certificate for adaptive corridors. [Cartwright, Future Directions, p. 479](https://doi.org/10.1093/molbev/msn275)

- [Paper PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Streaming code and convolution schedule](checks/smuve.py) and [verification](checks/verify.py). Install the check dependency with `python -m pip install -r checks/requirements.txt` and run `python checks/verify.py`.
- [Lean draft](lean/Smuve/Main.lean) and [standalone Palomar source](submission/palomar-submission.tar.gz) with [checksum](submission/SHA256SUMS). Eight Lean proofs remain unfinished. Lean and Comparator are deferred.

The verification includes rational lookback and corridor comparisons plus high-precision kernel spot checks. The corridor theorem is an exact-arithmetic statement. Treating floating-point evaluations as interval-certified arithmetic would require additional implementation. [Original implementation](https://github.com/reedacartwright/emdel/tree/58ea9d4db89c4a1852ba5405ef73c2eca6539ce3)

Reed A. Cartwright posed the original question. OpenAI Codex derived and drafted the results under research direction from The-Anh Vu-Le.
