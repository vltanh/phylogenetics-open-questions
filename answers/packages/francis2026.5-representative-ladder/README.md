# Representing conflicting rooted triples by normal networks

The [manuscript](docs/paper.pdf) gives a deterministic algorithm for fitting a binary normal network to nonnegative weighted rooted triples, including conflicting observations. A guarded ladder and a conditional-expectation relabelling give a certified coverage fraction approaching $(4\sqrt{2}-3)/3$ using a family with $O(\sqrt n)$ reticulations. An optional cap restricts the candidate templates. [TeX source](docs/paper.tex)

Run `python3 -B src/representative.py checks/example.json` for an example, optionally adding `--cap 1`. The input declares `taxa` and a list of `triples`. A row `[a,b,c,w]` assigns weight `w` to `ab|c`. The label range is from zero to one less than `taxa`, and weights are nonnegative integers or rational strings. Negative node IDs in the output identify internal vertices. The reported weight is the certified displayed weight.

Run `python3 -B checks/verify.py` for the switchings, score and relabelling checks. In `lean`, run `lake build` and `lake env lean scripts/Audit.lean`. [Source and verification scope](docs/REPORT.md)
