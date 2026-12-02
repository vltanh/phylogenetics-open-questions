# Cut spectra and quartet ranks after tensor copying

Repeated copies of arbitrary tensor coordinates yield a block-diagonal flattening across any cut. The blocks are the conditional matrices for assignments to the source variables copied to both sides. This gives the entire cut spectrum and the corresponding entropy formula, including all cuts of Bashford, Jarvis and Sumner's fully branched root tensor.

A second result recovers copy groups from four-leaf marginals in the presence of independent invertible terminal channels. Each source variable must have at least two copies. For outputs from different sources, the largest quartet rank for that row pair equals the support size of the two-source marginal. The test recovers all groups precisely when every distinct pair of source variables has joint support larger than the alphabet size.

This is a partial answer to [bashford2003.3](../../../questions/bashford2003.3.json). It treats copying itself and the specified terminal-channel model. General interleaved evolution and full multipartite orbit classification remain open in this treatment. The catalogue credits Sumner and Jarvis's published tangle result separately.

- [Draft PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Lean statements and unfinished proofs](LEAN.md)
- [Standalone Palomar source archive](palomar-source.zip) and [SHA-256](palomar-source.zip.sha256)
- [Reproduction script](checks/verify.py), which checks 106 exact cut identities and 228 quartet ranks

James D. Bashford, Peter D. Jarvis and Jeremy G. Sumner posed the original question. The-Anh Vu-Le directed this contribution. OpenAI Codex derived the results and prepared the draft, checks, and Lean source. Lean compilation is deferred.
