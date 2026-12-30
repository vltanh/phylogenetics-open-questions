# Ties and sparse errors in quartet consistency counting

The draft gives a recovery guarantee that allows some ties and a family where weak quartet consistency fails with the published tie break. QCC can fail even when the fraction of wrong quartet calls tends to zero. The $O(n^4)$ incremental implementation retains the published pair choices.

[Draft PDF](docs/paper.pdf) · [TeX](docs/paper.tex) · [Original paper](https://doi.org/10.4134/CKMS.2010.25.1.149)

Run `python checks/verify.py` for 194,601 exact quartet comparisons in the metric family, 70 in the harmless-tie fixture, and 160 dissimilarity matrices comparing the direct and incremental algorithms.

[Lean declarations](lean/QuartetCount/Main.lean) · [Standalone Palomar source archive](submission/palomar-submission.tar.gz)

Five proofs remain unfinished. Lean compilation and Comparator were deferred. OpenAI Codex prepared the new results and draft, directed by The-Anh Vu-Le. Cho, Joe and Kim introduced the question and algorithm. Mihaescu, Levy and Pachter's earlier strictly consistent example motivated the new family.
