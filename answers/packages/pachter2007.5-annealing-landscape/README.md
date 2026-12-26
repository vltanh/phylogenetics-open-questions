# Hardness and score barriers in sequence annealing

Catalogue question [pachter2007.5](../../../questions/pachter2007.5.json) asks about the expected-accuracy scoring landscape. The gain threshold decision problem is NP-complete. The paper gives a sparse exact pairwise optimizer and certificate, with lower bounds on greedy and melting behavior. [Schwartz, Sections 4.2 and 4.4](https://www2.eecs.berkeley.edu/Pubs/TechRpts/2007/EECS-2007-39.html)

- [Paper PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Pair optimizer and coherent-posterior generator](checks/anneal.py) and [exact checks](checks/verify.py). Run `python checks/verify.py` from this directory. No external Python dependencies are needed.
- [Lean draft](lean/AnnealScore/Main.lean) and [standalone Palomar source](submission/palomar-submission.tar.gz) with [checksum](submission/SHA256SUMS). The Lean statements contain proof admissions.

Ariel Stuart Schwartz posed the question. OpenAI Codex derived and drafted the results under research direction from The-Anh Vu-Le.
