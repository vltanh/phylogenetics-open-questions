# A strict phylogenetic hill-climbing trap on additive distances

This partial answer to [warnow1999.5](../../../questions/warnow1999.5.json) gives a six-leaf example where a wrong starting tree beats all 34 TBR neighbors under exactly fitted nonnegative weighted least squares. All pair weights and true branch lengths are positive. The strict gap also defeats SPR and NNI, and persists for consistently corrected distances from iid sites near the true metric.

The draft also bounds the number of steepest BME SPR moves from any starting tree using the published gain estimate for a correcting move. The polynomial-time statement applies to rational distances when the ratio of total internal length to positive noise slack is polynomially bounded. General equally weighted least squares and likelihood outside the published short-branch regime remain open here.

- [Manuscript PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Primary sources and prior-work audit](docs/SOURCES.md)
- [Exact rational enumeration and fitting checks](checks/verify.py)
- [Draft Lean statements](lean/HillClimbingTrap/Main.lean) and [Palomar metadata](lean/palomar/HillClimbingTrap/formalization.yaml)
- [Standalone Palomar source archive](palomar-hill-climbing-trap.tar.gz)

The project pins Lean and Mathlib. Seven proof obligations are unfinished. The graph characterization of TBR, sampling and continuity bridges, and published quantitative BME improvement are justified or cited in the manuscript. Lean and Comparator compilation were deferred.

Tandy Warnow posed the question and credited Mike Steel with the motivating observation. The-Anh Vu-Le directed this contribution. OpenAI Codex with GPT-6.2 prepared the mathematical draft, rational checks, and Lean statements.
