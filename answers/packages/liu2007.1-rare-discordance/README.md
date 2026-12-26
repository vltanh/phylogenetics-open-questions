# Bayesian species trees under bounded gene-tree discordance

This partial answer to `liu2007.1` gives an exact finite likelihood model,
posterior diagnostics and a sharp rooted-triple bound for an unrestricted
affected genealogy law. The method handles exact gene topologies or finite
locus likelihood tables. The finite-sample testing guarantee uses independent
observed topologies. The joint continuous branch-time problem and
mechanism-specific inference remain open.

- [Draft paper](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Source audit](docs/SOURCES.md) and [credits](docs/CREDITS.md)
- [Lean statements](lean/RareDiscordance/Results.lean) and [Palomar package](SUBMISSION.md)

Run `python3 checks/verify.py` from this directory for exact synthetic checks.
