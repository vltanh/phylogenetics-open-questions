# An indel process with spatial rates, copy origins and tandem slippage

A partial answer to `redelings2007.2`. This finite continuous-time model uses supplied zones on bounded abstract words. It gives separate channels for protected and higher-rate regions, fresh symbols, copying and tandem expansion or contraction. It tracks both the common origin of positions and whether they descend from the same birth event. Exact word likelihoods and certified ancestry posteriors follow from finite matrix calculations. A counterexample shows that the observed word likelihood can be invariant to the mark probabilities. [Source question, p. 15](https://doi.org/10.1186/1471-2148-7-40)

- [Paper PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Source and prior-work audit](docs/RESEARCH.md)
- [Synthetic prototype and checks](checks/verify.py) and [results](checks/results.json)
- [Draft Lean statements](lean/palomar/MarkedIndel/Solution.lean)
- [Standalone Palomar package](submission.zip) and [archive checksum](submission.zip.sha256)

Run `python3 -B checks/verify.py` from this directory with Python 3.10 or later. The standard-library prototype evaluates tiny, supplied abstract-word kernels and checks the likelihood projection, shared mark logic, and posterior enclosure. The model assumes supplied caps, zone boundaries and rates. Genome-scale alignment, calibration and empirical improvements in inference remain open.

Benjamin D. Redelings and Marc A. Suchard posed the question. The-Anh Vu-Le directed the research. Codex assisted with the literature audit, mathematical proofs, draft, prototype and Lean statements. Nine proof bodies remain unfinished. Lean and Comparator compilation were deferred. [Statement mapping and pins](SUBMISSION.md)
