# Long-branch attraction at positive rates of horizontal gene transfer

Catalogue question `roch2019.2` asks whether the short-locus inconsistency of partitioned likelihood and topology summaries persists with low-rate horizontal transfer. The draft gives a dated CFN quartet with positive-probability transfer discordance. With independent loci of any lengths up to a fixed upper bound, sufficiently small positive total transfer intensity preserves the strict bias toward the same wrong topology for fully partitioned ML, the source's quartet summary, and its filtered WSB* pipeline.

The rate condition uses the baseline expected score advantage and the largest adverse score on one alignment. It is sharp when the law conditional on a transfer event can be any alignment distribution. The manuscript also gives a closed-form threshold for one-site loci.

[Manuscript PDF](docs/paper.pdf) · [TeX source](docs/paper.tex) · [Lean draft status](LEAN.md) · [Standalone Palomar source](palomar-source.zip)

Run `python checks/verify.py` to enumerate the exact CFN distribution and optimized one-site scores, and check 6,048 point-mass contamination comparisons at 63 rational parameter values. The checks cover the exact one-site calculation. The continuous-time transfer construction is handled in the manuscript.

Sébastien Roch, Michael Nute and Tandy Warnow posed the question and proved the original no-transfer gaps. Sébastien Roch and Sagi Snir supplied the replacement transfer model. The-Anh Vu-Le directed this work. OpenAI Codex developed the bounds, checks and Lean draft.
