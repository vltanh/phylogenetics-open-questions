# Sample complexity for BHV Fréchet mean topology

Question `jaffe2026.1` asks for a statistical use of the folded walks, with topology sample complexity as its example.

The draft gives an explicit normal projection at every multifurcation of a retained BHV topology, whole-topology bounds that hold at all sample sizes after a specified horizon and a streaming estimator for a known ternary scaffold. A product family gives exact minimax risk, a matching simultaneous recovery rate and a refined sample threshold. At higher-arity vertices, a four-child construction explains why branchwise checks alone can miss a resolution.

- [Manuscript](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Prior-work and source audit](RESEARCH_NOTE.md)
- [Executable checks and formalization status](VERIFICATION.md)
- [Pinned Palomar source archive](palomar-source.zip) and [checksum](palomar-source.sha256)

Adam Quinn Jaffe posed the question. The-Anh Vu-Le directed the work. OpenAI Codex helped develop the proofs and drafted the manuscript, checks and Lean package.
