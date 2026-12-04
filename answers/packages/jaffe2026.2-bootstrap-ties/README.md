# Bootstrap bias for conditional unsticking probabilities

Question `jaffe2026.2` asks for guarantees for Jaffe's ordinary bootstrap unsticking-probability correction on open books.

The draft proves relative-log consistency at rate $n^{-1/2}$ for the native correction and computes its leading mean log bias. For the paper's symmetric three-page exponential example, the correction improves that bias and leaves a positive leading coefficient. The paired multiplier correction estimates the limiting error against the conditional probability given the observed prefix and cancels its leading mean log bias under fixed-law assumptions.

- [Manuscript](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Prior-work and implementation audit](RESEARCH_NOTE.md)
- [Reproducible checks and formalization status](VERIFICATION.md)
- [Pinned Palomar source archive](palomar-source.zip) and [checksum](palomar-source.sha256)

Adam Quinn Jaffe posed the question. The-Anh Vu-Le directed the work. OpenAI Codex helped develop the proofs and drafted the manuscript, checks and Lean package.
