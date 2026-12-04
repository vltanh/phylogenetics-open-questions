# Non-transitive orientations of Cartesian products

Question `docker2026.1` asks if non-transitive designated-source and designated-sink orientation is NP-hard on regular graphs of degree greater than three.

The draft shows that every non-transitive acyclic orientation of a Cartesian product with a unique source factors into its component orientations. The resulting orientation bijection and an explicitly oriented crown graph give NP-completeness for every fixed degree at least three. The reduction takes $O(k|V|)$ vertices from cubic input for target degree $k$.

- [Manuscript](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Source and prior-work audit](RESEARCH_NOTE.md)
- [Executable verification and draft status](VERIFICATION.md)
- [Pinned Palomar source archive](palomar-source.zip) and [checksum](palomar-source.sha256)

Janosch Döcker and Simone Linz posed the question and proved the cubic hardness premise. The-Anh Vu-Le directed the work. OpenAI Codex helped develop the proof and drafted the manuscript, checks and Lean package.
