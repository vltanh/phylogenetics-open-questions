# Certifying quintet votes for minimum quartet inconsistency

This package gives a polynomial kernel for complete Minimum Quartet Inconsistency and a safe per-quartet pruning rule for any error budget $k$. The size bound was already implied by quartet cleaning. The original question asks for a practically relevant kernel. Comparative performance of this rule remains unmeasured. [Gramm, §6.7, question 3](https://d-nb.info/973911271/34#page=120) · [Prior work and source audit](RESEARCH.md)

For each quartet $q$ and fifth taxon $x$, omit $q$ from the quintet and look up the missing resolution from the four remaining resolutions. When no completion exists, the quintet abstains. A proposed resolution $a$ remains in the domain exactly when

$$
(n-4)+\mathbf{1}[a\ne Q(q)]\le V_q(a)+k .
$$

Every feasible tree survives these domains. For $n\ge2k+4$, all domains are singletons in a yes-instance. The algorithm validates the resulting candidate or returns NO. Any unresolved instance has at most $2k+3$ taxa. A fixed five-taxon no-instance also covers $k=0$ when the output must itself be an MQI instance.

## Verification

The pinned build, axiom audit, and default-kernel Comparator passed all seven Lean targets. They verify the quintet table's one-coordinate recovery property, the counting arguments, and the domain necessity and uniqueness theorems. The [manuscript](docs/paper.tex) gives the graph interpretation, uses the classical five-local consistency theorem, and proves the runtime and kernel size. The shipped Comparator configuration also enables NanoDa.

```sh
node checks/check.mjs
cd lean
lake build
lake env lean scripts/Audit.lean
lake comparator --config=palomar/QuintetKernel/comparator.json
```
