# Silent codon rates and the limits of minimum mutation distances

Fitch and Margoliash proposed using the frequencies of minimum mutation scores to correct the scale of their cytochrome c tree. Each score is the minimum Hamming distance between compatible codons. [Original paper, pp. 280 and 283](https://doi.org/10.1126/science.155.3760.279)

A reversible single-nucleotide model can vary each synonymous third-position T/C rate independently while preserving every protein pattern law at fixed branch times. For time \(t>0\) and a stationary uniform root, the expected nucleotide count ranges over \((494t/61,\infty)\). Given an independently calibrated generator, root law and duration, the score histogram gives a conditional mean for independent identically distributed sites.

- [Manuscript](docs/paper.pdf), [TeX](docs/paper.tex), and [Lean claim map](docs/CLAIM_MAP.md)
- [Exact checks](checks/verify.py) and [generated results](checks/results.json)
- [Lean proofs](lean/SilentCodonRates/Main.lean) and [standalone archive](palomar-source.zip)

Run `python3 checks/verify.py` from the package directory. Run `lake build` and `lake env lean scripts/Audit.lean` from the pinned `lean` project.

The-Anh Vu-Le directed the research. OpenAI Codex developed the manuscript, checks, and formalization. The manuscript credits the original question and prior results.
