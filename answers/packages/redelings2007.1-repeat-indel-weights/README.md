# Repeat-indel weights for quartet likelihood

A partial answer to `redelings2007.1`. The draft gives the exact likelihood weight of an observed two–two pattern under a recurrent finite-state count model on quartets with equal pendant durations. Faster recurrence strictly reduces this weight in the symmetric binary model. For binary states with unequal frequencies and equal edge durations, the draft gives a sharp threshold and a counterexample to unconditional downweighting. [Source question, p. 15](https://doi.org/10.1186/1471-2148-7-40)

- [Paper PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Source and prior-work audit](docs/RESEARCH.md)
- [Exact vote and checks](checks/verify.py) and [results](checks/results.json)
- [Lean draft](lean/palomar/RepeatWeight/Solution.lean)
- [Standalone Palomar package](submission.zip) and [checksum](submission.zip.sha256)

Run `python3 -B checks/verify.py` using Python 3.10 or later. The standard-library script includes `split_votes`, an exact rational scorer for abstract binary data given the two stationary masses and the two edge-retention probabilities per character. It never treats individual positions of one tract as independent votes. Comparison of these weights requires fixed quartet geometry and homologous, independently evolving tracts. The model leaves calibration, broader repeat processes and joint alignment inference open.

The authoring toolchain and all Lake dependencies are pinned in `lean/`. Lean and Comparator compilation were deferred and all eight proof bodies are unfinished. [Statement mapping](SUBMISSION.md)

Benjamin D. Redelings and Marc A. Suchard posed the source question. The-Anh Vu-Le directed the work. Codex assisted with research, arguments, manuscript, exact checks and Lean draft.
