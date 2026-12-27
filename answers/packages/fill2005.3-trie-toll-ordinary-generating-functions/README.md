# Ordinary generating functions for power and logarithmic tolls in random tries

For a finite memoryless alphabet, the expected sum of a size toll over internal prefixes is a binomial splitting recurrence. Changing the ordinary generating-function variable to $x=z/(1-z)$ turns this recurrence into a renewal equation. The paper derives the leading means for $n^\alpha$ at every $\alpha>0$ and for $\log n$. The sublinear and logarithmic cases have explicit log-periodic profiles for lattice sources, with a Gamma factor relating the ordinary generating function's harmonics to the fixed-size harmonics.

This is a partial answer to [fill2005.3](../../../questions/fill2005.3.json). It gives radial asymptotics at the ordinary generating function's singularity and the leading fixed-size coefficient asymptotics. Full complex-domain expansions and higher-moment ordinary singularity transfer remain open in this treatment. The paper distinguishes its key-count toll from Janson's explicit logarithmic example, which counts every fringe-tree node.

- [Draft paper (PDF)](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Lean and Palomar source](lean/) and [standalone source archive](palomar-source.zip) with [SHA-256](palomar-source.zip.sha256)
- [Lean statement map and open proofs](LEAN.md)
- [Finite recurrence and periodic-profile checks](checks/verify.py), run with `python checks/verify.py`

The original question is due to James Allen Fill, Philippe Flajolet and Nevin Kapur. The-Anh Vu-Le directed the catalogue contribution. OpenAI Codex developed the argument, drafted the paper and Lean statements, and ran the numerical and catalogue checks. Lean compilation is deferred.
