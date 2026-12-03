# When gene tree edge collapse helps CAMUS quartet filtering

This is a draft answer to [camus.2](../../../questions/camus.2.json), posed
by James Willson and Tandy Warnow in section 6 of their CAMUS paper.
It proves exact contamination thresholds for CAMUS Algorithm 1 and gives
a finite-family guarantee after support filtering. On the same four-taxon
level-1 coalescent network, two calibrated estimation channels respond
oppositely to the published 75% collapse cutoff. The results explain a way
collapse can improve the score input and show how it can remove true signal.
They leave accuracy on the avian data and a generally optimal cutoff open.

- [Draft PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Exact checker](checks/verify.py), run with `python checks/verify.py`
- [Draft Lean](lean/) and [standalone Palomar archive](camus-collapse-palomar.zip)

OpenAI Codex developed the draft under vltanh's direction. Lean and
Comparator compilation were deferred, and the [Lean README](lean/README.md)
lists open proof work.
