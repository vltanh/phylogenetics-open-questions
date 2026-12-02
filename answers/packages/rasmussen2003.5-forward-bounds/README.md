# Certified early rejection in log-odds profile-HMM swarm training

Partial draft for [rasmussen2003.5](../../../questions/rasmussen2003.5.json). The paper bounds the fixed-data log-odds fitness before doing any sequence-level Forward steps, then tightens the bound over shared prefixes. A candidate below its incumbent's exact score can be rejected. With a fixed random draw stream and tie rules, a comparison-based log-odds swarm makes the same best updates and follows the same trajectory. A family of explicit workloads skips every losing candidate evaluation. The reduction on the published benchmarks, the proposed changes to swarm dynamics and the alternate sum-of-pairs objective remain open.

- [Paper source](docs/paper.tex) and [PDF](docs/paper.pdf)
- [Source and prior-work audit](RESEARCH.md)
- [Exact finite checks](checks/verify.py), run with `python3 checks/verify.py`
- [Draft Lean statements](lean/ForwardBounds/Main.lean) and [Lean notes](lean/README.md)
- [Standalone Palomar archive](palomar-source.zip) and [SHA-256 checksum](palomar-source.zip.sha256)

Thomas Kiel Rasmussen and Thiemo Krink posed the evaluation question. The-Anh Vu-Le directed the research. OpenAI Codex developed the result, checks, Lean draft and Palomar files.
